(** Reuse one closed arithmetic certificate for every single-cut input. The
    compiler below has no classical parameter. The separate existence theorem
    makes the remaining use of classical reasoning explicit. *)
From Stdlib Require Import NArith.NArith Bool.Bool.
From Hw Require Import Theories Syntax Hilbert ProofCode HSetSemantics EAInterpretation
 FullNATInterpretation CertifiedProofSearch.
From CutTransfer Require Transfer.
From Pi1Limits Require GraphCertificate GraphInstall RelativeCardReadActual DirectNumbers.
Unset Implicit Arguments.

Definition accepts n (word:N) := check_code_for TH (GraphCertificate.sentence n) word.
Definition seed := exists n word, accepts n word = true.
Theorem exact_seed : seed <-> GraphCertificate.certificate.
Proof.
 split.
 - intros[n [word ok]];exists n;exact(@code_checker_sound TH _ word ok).
 - intros[n pr];destruct(@code_checker_complete TH _ pr)as[word ok];now exists n,word.
Qed.
Theorem single (ready:seed) : DirectNumbers.produces false.
Proof.
 intros phi legal src.
 exact(RelativeCardReadActual.family (GraphInstall.uniform(proj1 exact_seed ready))phi legal src).
Defined.
Theorem numerical (ready:seed):DirectNumbers.total false.
Proof. exact(DirectNumbers.from_compiler false (single ready)). Qed.
Theorem seed_exists (classic:h_classical):seed.
Proof. exact(proj2 exact_seed(GraphCertificate.classical_certificate classic)). Qed.
Print Assumptions single.
Print Assumptions numerical.
Print Assumptions seed_exists.
