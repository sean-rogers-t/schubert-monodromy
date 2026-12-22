# Special Schubert problems. Branch and pencil review

The review refers to the unchanged 19 December 2026 draft. The SHA-256 of the manuscript source used was 4fb31e8e2a0f14582c85e2f56957911f06da360f129a0af186efafcf3df90cfe.

Run python verify_branch.py with SymPy and assertions enabled to check the calculations on page 6. The reference transcript was produced with SymPy 1.12. These calculations test specific examples. The general arguments on pages 2 through 5 are mathematical proofs for review, not machine-verified results.

Compile schubert-branch-review.tex separately with Tectonic or pdfLaTeX for the body with plain page numbers. To reproduce the distributed headers and footers, run python build_review.py in a new directory with the note source and Tectonic on PATH, using Python with pypdf and ReportLab. The build writes review.tex and local PDF files.

The internal audit was carried out with OpenAI Codex. No material was submitted for publication or external review.
