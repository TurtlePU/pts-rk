(** The lookup premise of a measured read refers to the physical source
    table. In the empty source telescope this premise is impossible. *)
From PTSrk.SelfConsistency Require Import ArithmeticNormalLookupValues.
From ManuscriptFaithfulMeasured Require Contract.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Theorem empty G t tags q R W P V K d D E
 (original : derives G (model q R (Succ q))) :
 derives G (Contract.context t tags q R W P V K d (atom GEmpty) D E).
Proof.
 apply Contract.put. intros J f move p query. apply false_elim.
 pose proof (move _ original) as source. rewrite model_rename in source.
 exact (ArithmeticNormalLookupValues.empty_lookup J (rename_term f q) (rename_term f R)
   (p 0) (p 1) source (and_left _ _ _ query)).
Qed.

Print Assumptions empty.
