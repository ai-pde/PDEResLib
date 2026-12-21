document.addEventListener("DOMContentLoaded", () => {
  for (const block of document.querySelectorAll(".bp_graph_fullwidth")) {
    const canvas = block.querySelector(".bp_graph_canvas");
    const dataElement = canvas?.querySelector("script.bp-graph-data");
    if (!dataElement) continue;
    const data = JSON.parse(dataElement.textContent);
    const original = data.variants.find(view => view.key === "full");
    if (!original) continue;
    const children = new Map();
    for (const {source, target} of data.edges) {
      if (!children.has(source)) children.set(source, []);
      children.get(source).push(target);
    }
    const names = new Map(data.nodes.map(node => [node.previewKey, node.label]));
    const byId = new Map(original.previewKeyByNodeId.map(([id, key]) => [id, names.get(key)]));
    const folded = new Set();
    const hint = document.createElement("p");
    hint.textContent = "Click a branch to fold or unfold it. Click a leaf or Shift-click a branch to preview its topic.";
    canvas.before(hint);

    function markBranches() {
      for (const node of canvas.querySelectorAll("g.node")) {
        const name = byId.get(node.id);
        if (children.has(name)) {
          node.setAttribute("role", "button");
          node.setAttribute("aria-label", name);
          node.setAttribute("aria-expanded", String(!folded.has(name)));
        }
      }
    }
    new MutationObserver(markBranches).observe(canvas, {subtree: true, childList: true});

    // Keep the original DOT and its native styling. Each full-view statement
    // emitted by the pinned renderer describes one quoted node or edge per line.
    function visibleDot() {
      const hidden = new Set();
      function hideDescendants(parent) {
        for (const child of children.get(parent) || []) {
          if (hidden.has(child)) continue;
          hidden.add(child);
          hideDescendants(child);
        }
      }
      folded.forEach(hideDescendants);
      const lines = [];
      for (let line of original.dot.split("\n")) {
        const match = /^\s*("(?:\\.|[^"\\])*")(?:\s*->\s*("(?:\\.|[^"\\])*"))?\s*\[/.exec(line);
        if (match) {
          const source = JSON.parse(match[1]);
          if (hidden.has(source) || (match[2] && hidden.has(JSON.parse(match[2])))) continue;
          if (!match[2] && folded.has(source)) {
            line = line.replace(/(\blabel="(?:\\.|[^"\\])*)"/, '$1 [+]"');
          }
        }
        lines.push(line);
      }
      return lines.join("\n");
    }

    function toggle(event) {
      if (event.shiftKey || event.ctrlKey || event.metaKey || event.altKey) return;
      if (event.type === "keydown" && !["Enter", " "].includes(event.key)) return;
      const node = event.target.closest("g.node");
      const name = node && byId.get(node.id);
      const controller = block.__bpGraphController;
      if (!children.has(name) || controller?.getActiveVariant().key !== "full") return;
      event.preventDefault();
      event.stopImmediatePropagation();
      if (event.repeat) return;
      if (folded.has(name)) folded.delete(name); else folded.add(name);
      controller.getActiveVariant().dot = visibleDot();
      controller.render();
    }
    canvas.addEventListener("click", toggle, true);
    canvas.addEventListener("keydown", toggle, true);
  }
});
