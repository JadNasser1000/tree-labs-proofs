# Licence for the papers

The manuscripts in this repository (every `paper/` folder: `.tex` sources and the PDFs built from them) are
Copyright (c) 2026 Jad Nasser and licensed under the Creative Commons Attribution 4.0 International licence
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/

All code, Lean sources, scripts and data written for this repository are under the MIT licence in `LICENSE`,
except for the following third-party code, which retains its Apache License 2.0:

- `fourier-kirkwood-dirac/lean/Pontryagin/`: adapted from shosonoda/pontryagin
  (https://github.com/shosonoda/pontryagin, revision 4f72437124104369dc18ac380061bc2006f8e392);
  see `fourier-kirkwood-dirac/lean/LICENSE-PONTRYAGIN.txt` and `PONTRYAGIN-NOTICE.md`.
- `fourier-kirkwood-dirac/lean/Spriet/CompactComponent.lean`: adapts arguments from Mathlib
  (Apache License 2.0), as recorded in `PONTRYAGIN-NOTICE.md`.
- The shear project includes three upstream Mathlib modules under local names, LocalTaylor.lean, LocalMixed.lean and LocalStar.lean, in kerr-newman-ads-mots/shear-counterexample/. See the [source mapping and upstream licence](kerr-newman-ads-mots/shear-counterexample/MATHLIB-NOTICE.md).
