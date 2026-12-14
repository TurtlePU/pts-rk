(** Shift a contracted beta equation into an actual target checker. Only the
    old contraction and the three actual shifts are supplied. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax ArithmeticShiftSubstitution ArithmeticInterchangeCarrier ArithmeticScopeCarrier ArithmeticShiftScope ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionShiftSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation raw R C k u t v:=(fact R (Succ C) Substitute [k;u;t;v]).
Local Abbreviation slide R C k t v:=(fact R (Succ C) Shift [k;t;v]).
Local Abbreviation scoped R C n t:=(fact R (Succ C) Scope [n;t]).
Definition reconcile G C R k u v t s x h y (M:derives G (check C R (Succ C)))
 (S0:derives G (raw R C Zero u t s)) (X:derives G (slide R C k s x)) (V:derives G (slide R C k u v))
 (H:derives G (slide R C (Succ k) t h)) (Y:derives G (raw R C Zero v h y)):derives G (Eq x y).
Proof.
 pose (B:=ArithmeticInterchangeCarrier.limit C);eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|].
 pose proof (renaming _ _ S M) as m;rewrite model_rename in m.
 unfold shift_formula;cbn [rename_formula].
 eapply (ArithmeticShiftSubstitution.original_square _ (shift_term C) (shift_term R) (shift_term B) (Var 0) Zero (shift_term k) (shift_term u) (shift_term v) (shift_term t) (shift_term s) (shift_term x) (shift_term h) (shift_term y)).
 1: apply under;exact m.
 1: eapply and_right;apply here.
 1: unfold B,shift_term;rewrite ArithmeticInterchangeCarrier.limit_rename;apply reflexive.
 1: apply ArithmeticOrderDeductions.zero.
 all: apply under;match goal with | |-derives _ _ =>
 first [let Z:=fresh in pose proof (renaming _ _ S S0) as Z;rewrite fact_rename in Z;exact Z|
 let Z:=fresh in pose proof (renaming _ _ S X) as Z;rewrite fact_rename in Z;exact Z|
 let Z:=fresh in pose proof (renaming _ _ S V) as Z;rewrite fact_rename in Z;exact Z|
 let Z:=fresh in pose proof (renaming _ _ S H) as Z;rewrite fact_rename in Z;exact Z|
 let Z:=fresh in pose proof (renaming _ _ S Y) as Z;rewrite fact_rename in Z;exact Z] end.
Defined.
Definition choose_raw G C R W T n k v t Z (M:derives G (check C R (Succ C))) (N:derives G (check W T (Succ W)))
 (B:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target C) W)) (V:derives G (scoped R C n v)) (H:derives G (scoped R C (Succ n) t)) (I:derives G (Le k n))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall y,
 derives K (raw (rename_term f T) (rename_term f W) (rename_term f k) (rename_term f v) (rename_term f t) y)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticExistingRawSubstitution.construct G C R W T n k v t M N B V H I) as F.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 W);[|exact F];unfold ArithmeticQuantifierBlocks.raise;
 eapply (go _ (fun i=>1+i) (ArithmeticFusedZeroFrameWitnesses.raised 1 W G _) (Var 0));apply here.
Defined.
Definition original G C R W T n k u v t s x h
 (M:derives G (check C R (Succ C))) (N:derives G (check W T (Succ W))) (B:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target C) W))
 (I:derives G (Le C W)) (U:derives G (scoped R C (Succ n) v)) (A:derives G (scoped R C (Succ (Succ n)) h))
 (S0:derives G (raw R C Zero u t s)) (X:derives G (slide R C k s x)) (V:derives G (slide R C k u v)) (H:derives G (slide R C (Succ k) t h)):derives G (raw T W Zero v h x).
Proof.
 eapply (choose_raw G C R W T (Succ n) Zero v h);[exact M|exact N|exact B|exact U|exact A|apply ArithmeticOrderDeductions.zero|].
 intros K f m y Y;rewrite fact_rename;cbn [map rename_term].
 pose proof (m _ N) as nn;rewrite model_rename in nn;pose proof (m _ M) as mm;rewrite model_rename in mm.
 assert (include0:forall op xs,derives G (fact R (Succ C) op xs)->derives K (fact (rename_term f T) (Succ (rename_term f W)) op (map (rename_term f) xs))).
 { intros op xs h0;pose proof (m _ h0) as hh;rewrite fact_rename in hh;eapply ArithmeticModelCarrier.original_fact;[exact (m _ I)|exact mm|exact nn|exact hh]. }
 pose proof (reconcile K (rename_term f W) (rename_term f T) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f t) (rename_term f s) (rename_term f x) (rename_term f h) y nn (include0 _ _ S0) (include0 _ _ X) (include0 _ _ V) (include0 _ _ H) Y) as eqv.
 eapply ArithmeticFactTransport.transport;[|exact Y];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact eqv|exact tt]]]].
Defined.
End ArithmeticSuperdevelopmentSubstitutionShiftSquare.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionShiftSquare.original.
