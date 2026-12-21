import PDEBlueprint.Statements
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "PDEResLib blueprint" =>

# Overview

PDEResLib organizes its formalization of partial differential equations into two parts.
Toolkit collects shared mathematical tools. Research streams groups the applications by equation and research area.
Expand a topic in either chapter to read its description and selected Lean declarations.

In the Dependency Graph, each arrow connects a broader topic to one of its subtopics.
Click a branch to fold or unfold it. Click a leaf or Shift-click a branch to preview the topic.

# Toolkit

{pdeTopicTree "Toolkit"}

# Research streams

{pdeTopicTree "Research streams"}

{blueprint_graph}

{blueprint_summary}

# Blueprint Bibliography
%%%
number := false
%%%

{pdeBibliography}
