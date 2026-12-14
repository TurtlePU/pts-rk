(** Bounded storage of an actual rank row and every binder guard at its
    very same output label. The two context depths are explicit to permit
    raw replacement calls at cutoffs other than zero. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFiniteSetActions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram ArithmeticContractumStampStore ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuardedAllocation.
Module ArithmeticGuardedContractumStore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation rankrow:=ArithmeticContractumStampStore.row.
Local Abbreviation origin:=ArithmeticStampCopyGuardedSource.origin.
Definition row A D k m n t g U Z l h W R V Q H:=And (rankrow A D k m t g U Z l h) (origin V Q W R H n t l).
Definition stored B A D k m n t g:=exists_block 9 B (row (up 9 A) (up 9 D) (up 9 k) (up 9 m) (up 9 n) (up 9 t) (up 9 g) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma row_ren A D k m n t g U Z l h W R V Q H f:rename_formula f (row A D k m n t g U Z l h W R V Q H)=row (rn f A) (rn f D) (rn f k) (rn f m) (rn f n) (rn f t) (rn f g) (rn f U) (rn f Z) (rn f l) (rn f h) (rn f W) (rn f R) (rn f V) (rn f Q) (rn f H).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticContractumStampStore.row_ren,ArithmeticStampCopyGuardedSource.origin_ren;reflexivity. Qed.
Lemma origin_sub V Q W R H n t l f:subst_formula f (origin V Q W R H n t l)=origin (st f V) (st f Q) (st f W) (st f R) (st f H) (st f n) (st f t) (st f l).
Proof. unfold origin;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticSelectedStampProgram.model_subst,ArithmeticGuardedStampProgram.model_subst,ArithmeticGuardedStampProgram.guarded_subst;reflexivity. Qed.
Lemma row_sub A D k m n t g U Z l h W R V Q H f:subst_formula f (row A D k m n t g U Z l h W R V Q H)=row (st f A) (st f D) (st f k) (st f m) (st f n) (st f t) (st f g) (st f U) (st f Z) (st f l) (st f h) (st f W) (st f R) (st f V) (st f Q) (st f H).
Proof. unfold row;cbn [subst_formula];rewrite ArithmeticContractumStampStore.row_sub,origin_sub;reflexivity. Qed.
Lemma stored_ren B A D k m n t g f:rename_formula f (stored B A D k m n t g)=stored (rn f B) (rn f A) (rn f D) (rn f k) (rn f m) (rn f n) (rn f t) (rn f g).
Proof. unfold stored;rewrite block_rename,row_ren,!up_rename;reflexivity. Qed.
Definition fee U:=Add U (cap(Succ U)).
Definition cost U W V:=Add (fee U) (Add (fee W) (fee V)).
Definition holds B U W V:=Le (cost U W V) B.
Lemma holds_ren B U W V f:rename_formula f (holds B U W V)=holds (rn f B) (rn f U) (rn f W) (rn f V).
Proof. reflexivity. Qed.
Local Ltac summand:=first [apply reflexive|match goal with |-derives _ (Le _ (Add ?l ?r))=>first [eapply transitive with (t:=l);[summand|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive with (t:=r);[summand|apply ArithmeticDigitBounds.extend_left]] end].
Definition pack G B A D k m n t g U Z l h W R V Q H
 (C:derives G (holds B U W V)) (Zb:derives G (ArithmeticStampCopyGuardedAllocation.small U Z)) (Rb:derives G (ArithmeticStampCopyGuardedAllocation.small W R)) (P:derives G (ArithmeticStampCopyGuardedAllocation.paid V Q H))
 (M:derives G (rankrow A D k m t g U Z l h)) (O:derives G (origin V Q W R H n t l)):derives G (stored B A D k m n t g).
Proof.
 pose proof (and_left _ _ _ P) as qb;pose proof (and_right _ _ _ P) as hb;pose proof (and_right _ _ _ M) as e.
 pose proof (ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ (Succ U) ArithmeticCheckerProgram.Context [k;m;t;l;g;h] 3 e)) as lb.
 pose proof (ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ (Succ U) ArithmeticCheckerProgram.Context [k;m;t;l;g;h] 5 e)) as fb.
 eapply (ArithmeticWitnessAssignments.witnesses _ 9 _ _ (fun i=>nth i [H;Q;V;R;W;h;l;Z;U] Zero)).
 - intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] j;try lia;cbn [nth]. all: eapply transitive;[|exact C]. all: unfold cost,fee;first [summand|eapply transitive;[first [exact Zb|exact Rb|exact qb|exact hb|exact lb|exact fb]|summand]].
 - rewrite row_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Qed.
End ArithmeticGuardedContractumStore.
Print Assumptions ArithmeticGuardedContractumStore.pack.
