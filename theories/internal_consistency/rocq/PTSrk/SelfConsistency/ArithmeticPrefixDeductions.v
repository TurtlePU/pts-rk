(** Restrict an existing bounded universal certificate to a smaller prefix.
    The order implication is proved inside EA, not supplied by native truth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDomainDeductions.
Module ArithmeticPrefixDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition restrict G s t A (H:derives G (Le s t)) (P:derives G (BAll t A)) :
  derives G (BAll s A).
Proof.
  pose proof (fresh_all G _ P) as HP.
  pose proof (renaming G _ S H) as HL.
  change (derives (map shift_formula G) (Le (shift_term s) (shift_term t))) in HL.
  apply all_intro,imp_intro;eapply imp_elim;[apply under;exact HP|].
  eapply transitive;[apply here|apply under;exact HL].
Defined.
End ArithmeticPrefixDeductions.
Print Assumptions ArithmeticPrefixDeductions.restrict.
