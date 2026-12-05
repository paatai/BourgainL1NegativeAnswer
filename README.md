# Bourgain L¹ Negative Answer — Lean 4 Formalization

Lean 4 formalization of the main theorems of

> *A negative answer to a question of Bourgain on \(L^1\) norms of exponential sums*
> Curated by Paata Ivanisvili, 28 November 2026
> (Vibe proofs #36; also available as `paper/bourgain_negative_answer.pdf`)

## Main statements to formalize

1. **Theorem (negative answer).** \(\lim_{n\to\infty}\beta_n = 1\), where
   \(\beta_n = \sup_{|S|=n}\| |S|^{-1/2}\sum_{s\in S} e^{2\pi i s\theta}\|_{L^1(\mathbb T)}\).
   In particular there is no absolute \(\varepsilon>0\) such that
   \(\|X_S\|_{L^1}\le 1-\varepsilon\) for every finite \(S\subset\mathbb Z\) with \(|S|\ge 2\).

2. **Theorem (biased flatness).** For every \(\rho\in(0,1)\) and \(\eta>0\) there is \(N_0\) such that for every integer \(N\ge N_0\) there is a set \(S\subset\{0,\dots,N-1\}\) with
   \[
   \max_{t\in\mathbb T}\Big|\sum_{k=0}^{N-1}(1_S(k)-\rho)\,e^{2\pi i kt}\Big|
   \le (1+\eta)\sqrt{\rho(1-\rho)N}.
   \]

The paper reduces (1) to (2). Formalize both.

## Sources

- `paper/bourgain_negative_answer.tex` — full paper source
- `paper/bourgain_negative_answer.pdf` — compiled paper
- `paper/bourgain_negative_answer_two_page_proof.pdf` — 2-page simplified construction proof

## Privacy

Keep this repository **private**. Do not push to a public remote, do not open a public mirror, and do not put personal or company email addresses in commits, trailers, or file contents. Use the author name `Paata Ivanishvili` and email `ivanishvili.paata@gmail.com` for public-facing git metadata if any is needed.

## Status

Formalization in progress.
