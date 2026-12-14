(** Store the actual rank observer and its entry at a single elementary
    ceiling. The ceiling uses the input carrier even when the argument
    decoration was chosen existentially. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticProductComparison ArithmeticExponentLaws ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionResult
 ArithmeticRankedSubstitutionSupply ArithmeticRankedSubstitutionFrame ArithmeticOffsetSubstitutionSetup.
Module ArithmeticContractumStampStore.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation model:=ArithmeticRankedRedexProgram.model.
Local Abbreviation cost:=ArithmeticRankedSubstitutionBudget.cost.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Definition fields (C W k l:term) (i:nat):=match i with 7=>W|9=>k|11=>l|_=>C end.
Definition price C W k l:=cost (fields C W k l) C.
Definition ceiling C W k:=let V:=price C W k C in Add V (cap (Succ V)).
Lemma price_ren C W k l f:rn f (price C W k l)=price (rn f C) (rn f W) (rn f k) (rn f l).
Proof. unfold price;rewrite ArithmeticRankedSubstitutionBudget.cost_rename;reflexivity. Qed.
Lemma ceiling_ren C W k f:rn f (ceiling C W k)=ceiling (rn f C) (rn f W) (rn f k).
Proof. unfold ceiling,cap;cbn [rename_term];rewrite price_ren;reflexivity. Qed.
Definition monotone G t:forall p q:fs,(forall j,derives G (Le (p j) (q j)))->derives G (Le (subst_term p t) (subst_term q t)).
Proof. induction t;intros p q h;cbn [subst_term];first [apply h|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone,IHt,h|
 apply ArithmeticAdditionOrder.monotone;auto|apply ArithmeticProductComparison.monotone;auto|apply ArithmeticExponentLaws.monotone,IHt,h]. Defined.
Definition coordinates (C W k l:term) (i:nat):=match i with 0=>C|1=>W|2=>k|_=>l end.
Definition bound G C W k l (H:derives G (Le l C)):derives G (Le (price C W k l) (price C W k C)).
Proof. apply (monotone G (price (Var 0) (Var 1) (Var 2) (Var 3)) (coordinates C W k l) (coordinates C W k C)).
 intros [|[|[|i]]];first [apply reflexive|exact H]. Defined.
Definition row W R k n t g V Z l h:=And (model V R (Succ W) Z) (mark Z V k n t l g h).
Definition stored B W R k n t g:=exists_block 4 B (row (up 4 W) (up 4 R) (up 4 k) (up 4 n) (up 4 t) (up 4 g) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma row_ren W R k n t g V Z l h f:rename_formula f (row W R k n t g V Z l h)=row (rn f W) (rn f R) (rn f k) (rn f n) (rn f t) (rn f g) (rn f V) (rn f Z) (rn f l) (rn f h).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity. Qed.
Lemma row_sub W R k n t g V Z l h f:subst_formula f (row W R k n t g V Z l h)=row (subst_term f W) (subst_term f R) (subst_term f k) (subst_term f n) (subst_term f t) (subst_term f g) (subst_term f V) (subst_term f Z) (subst_term f l) (subst_term f h).
Proof. unfold row;cbn [subst_formula];rewrite ArithmeticRankedRedexProgram.model_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity. Qed.
Lemma stored_ren B W R k n t g f:rename_formula f (stored B W R k n t g)=stored (rn f B) (rn f W) (rn f R) (rn f k) (rn f n) (rn f t) (rn f g).
Proof. unfold stored;rewrite block_rename,row_ren,!up_rename;reflexivity. Qed.
Definition pack G B W R k n t g V Z l h (b:derives G (Le V B)) (z:derives G (Le Z B))
 (m:derives G (model V R (Succ W) Z)) (e:derives G (mark Z V k n t l g h)):derives G (stored B W R k n t g).
Proof. eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i:nat=>match i with 0=>h|1=>l|2=>Z|_=>V end)).
 - intros [|[|[|[|i]]]] H;try lia;first [exact z|exact b|eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
 first [exact (ArithmeticCheckerFacts.field_bound _ _ (Succ V) ArithmeticCheckerProgram.Context [k;n;t;l;g;h] 5 e)|
 exact (ArithmeticCheckerFacts.field_bound _ _ (Succ V) ArithmeticCheckerProgram.Context [k;n;t;l;g;h] 3 e)]|exact b]].
 - rewrite row_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption. Defined.
Theorem store G (p:fs) P B (F:ArithmeticRankedSubstitutionSupply.source G p P)
 (U:derives G (Le (cost p (p 22)) B)) (C:derives G (Le (cap (Succ (cost p (p 22)))) B)):
 derives G (stored B (p 7) (p 6) (p 9) (p 35) (p 36) (p 32)).
Proof. eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (cost p (p 22)) (p 6) (Succ (p 7)))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D);pose proof (and_left _ _ _ (here J D)) as bz;pose proof (and_right _ _ _ (here J D)) as zz end.
 unfold shift_formula;rewrite stored_ren;unfold shift_term in zz;rewrite ArithmeticRankedSubstitutionBudget.cost_rename in zz.
 pose proof (ArithmeticRankedSubstitutionSupply.at_target _ (ren S p) (ArithmeticOffsetSubstitutionSetup.rename_parameters S P) (Var 0) (ArithmeticRankedSubstitutionSupply.lift _ _ _ _ S m F) zz) as e.
 eapply ArithmeticRankedSubstitutionResult.open_output;[exact e|];intros J q l h a d;rewrite stored_ren.
 eapply pack;[exact (a _ (m _ U))|apply (a _ (transitive _ _ _ _ bz (m _ C)))|pose proof (a _ zz) as Z;rewrite ArithmeticRankedRedexProgram.model_rename in Z;exact Z|exact (and_left _ _ _ (and_right _ _ _ d))].
Qed.
End ArithmeticContractumStampStore.
Print Assumptions ArithmeticContractumStampStore.bound.
Print Assumptions ArithmeticContractumStampStore.store.
