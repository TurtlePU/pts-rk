(** Stable virtual typing at an insertion below any number of retained
    binders. The realization table is shared by both sides of a binder.
    Only the original zero-cutoff entry needs the numerical seed guard. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFiniteSetActions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetTransport ArithmeticTypingOffsetHeads ArithmeticOffsetContextData
 ArithmeticTypingOffsetModels ArithmeticOffsetContextSyntax ArithmeticOffsetContextParameters ArithmeticLeastModelSubstitution ArithmeticPositiveSyntax ArithmeticHornModelSubstitution ArithmeticDigitSubstitution ArithmeticContextInsertionBounds ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry ArithmeticFusedZeroSelection.
Module ArithmeticFusedFutureInsertions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation tr:=rename_term.
Local Abbreviation change:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation offset:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation scope P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Local Abbreviation ins P I n D k E:=(ArithmeticOffsetContextData.insertion I (Succ (context_bound P)) n D k E).
Local Abbreviation wf P n E:=(fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;E]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition table P d I:=ArithmeticOffsetContextSyntax.model (contexts (change P d I)) I (Succ (context_bound P)).
Lemma table_ren P d I f:rename_formula f (table P d I)=table (rename_parameters f P) (tr f d) (tr f I).
Proof. unfold table;rewrite ArithmeticOffsetContextSyntax.model_rename,contexts_rename,ArithmeticTypingOffsetReamount.at_amount_rename;reflexivity. Qed.
Lemma ctx_lift P f:ArithmeticOffsetContextParameters.subst_parameters (lift_subst f) (ArithmeticOffsetContextParameters.rename_parameters Datatypes.S P)=ArithmeticOffsetContextParameters.rename_parameters Datatypes.S (ArithmeticOffsetContextParameters.subst_parameters f P).
Proof. unfold ArithmeticOffsetContextParameters.subst_parameters,ArithmeticOffsetContextParameters.rename_parameters;rewrite !ArithmeticOffsetContextParameters.map_parameters_compose;apply ArithmeticOffsetContextParameters.map_parameters_ext;intro t;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma table_sub P d I f:subst_formula f (table P d I)=table (subst_parameters f P) (subst_term f d) (subst_term f I).
Proof. unfold table,ArithmeticOffsetContextSyntax.model;rewrite ArithmeticLeastModelSubstitution.least_subst.
 set (p:=contexts (change P d I)).
 replace (contexts (change (subst_parameters f P) (subst_term f d) (subst_term f I))) with (ArithmeticOffsetContextParameters.subst_parameters f p) by (unfold p;rewrite contexts_subst,ArithmeticTypingOffsetReamount.at_amount_subst;reflexivity).
 unfold ArithmeticOffsetContextSyntax.operator,ArithmeticOffsetContextSyntax.base_operator,ArithmeticOffsetContextSyntax.lift_operator.
 cbn [ArithmeticPositiveSyntax.substitute];rewrite !ArithmeticHornModelSubstitution.witnesses_subst.
 cbn [ArithmeticPositiveSyntax.substitute subst_formula];rewrite ArithmeticOffsetContextData.base_point_subst,ArithmeticOffsetContextData.guards_subst,!ArithmeticOffsetContextParameters.up_parameters_subst,ctx_lift.
 rewrite !ArithmeticOffsetContextSyntax.context_bound_rename,ArithmeticDigitSubstitution.lift_shift,!ArithmeticContextInsertionBounds.query_subst,!ArithmeticOffsetContextData.binary_subst;reflexivity.
Qed.
Lemma table_bounded P d I:bounded (table P d I).
Proof. apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticOffsetContextSyntax.operator_bounded. Qed.
Definition world P d I n D k E:=And (table P d I) (And (Le d (amount P)) (And (Le I (cap (Succ (context_bound P))))
 (And (ins P I n D k E) (wf P (Add n d) E)))).
Definition possible P n D t A d I k E u V:=And (world P d I n D k E) (And (offset P k d t u) (offset P k d A V)).
Definition point P n D t A d I k E u V:=Imp (possible P n D t A d I k E u V) (ty (out P) (Add n d) E u V).
Definition box P:=ArithmeticFusedZeroSelection.sum [amount P;cap (Succ (context_bound P));context_bound P;offset_bound P].
Definition all P n D t A:=alls 6 (box P) (point (up_parameters 6 P) (up 6 n) (up 6 D) (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma world_ren P d I n D k E f:rename_formula f (world P d I n D k E)=world (rename_parameters f P) (tr f d) (tr f I) (tr f n) (tr f D) (tr f k) (tr f E).
Proof. unfold world;cbn [rename_formula];rewrite table_ren,ArithmeticOffsetContextData.insertion_rename,fact_rename;reflexivity. Qed.
Lemma world_sub P d I n D k E f:subst_formula f (world P d I n D k E)=world (subst_parameters f P) (subst_term f d) (subst_term f I) (subst_term f n) (subst_term f D) (subst_term f k) (subst_term f E).
Proof. unfold world;cbn [subst_formula];rewrite table_sub,ArithmeticOffsetContextData.insertion_subst,fact_subst;reflexivity. Qed.
Lemma possible_ren P n D t A d I k E u V f:rename_formula f (possible P n D t A d I k E u V)=possible (rename_parameters f P) (tr f n) (tr f D) (tr f t) (tr f A) (tr f d) (tr f I) (tr f k) (tr f E) (tr f u) (tr f V).
Proof. unfold possible;cbn [rename_formula];rewrite world_ren,!ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma possible_sub P n D t A d I k E u V f:subst_formula f (possible P n D t A d I k E u V)=possible (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f I) (subst_term f k) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold possible;cbn [subst_formula];rewrite world_sub,!ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma point_ren P n D t A d I k E u V f:rename_formula f (point P n D t A d I k E u V)=point (rename_parameters f P) (tr f n) (tr f D) (tr f t) (tr f A) (tr f d) (tr f I) (tr f k) (tr f E) (tr f u) (tr f V).
Proof. unfold point;cbn [rename_formula];rewrite possible_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma point_sub P n D t A d I k E u V f:subst_formula f (point P n D t A d I k E u V)=point (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f I) (subst_term f k) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite possible_sub,ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma all_ren P n D t A f:rename_formula f (all P n D t A)=all (rename_parameters f P) (tr f n) (tr f D) (tr f t) (tr f A).
Proof. unfold all;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma all_sub P n D t A f:subst_formula f (all P n D t A)=all (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof. unfold all;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma all_bounded P n D t A:bounded (all P n D t A).
Proof. unfold all,point,possible,world;apply alls_bounded;repeat first [apply table_bounded|apply ArithmeticOffsetContextData.insertion_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply bounded_imp|apply bounded_and|constructor]. Qed.
Definition use G P n D t A d I k E u V (prior:derives G (all P n D t A)) (ask:derives G (possible P n D t A d I k E u V)):derives G (ty (out P) (Add n d) E u V).
Proof.
 pose proof (and_left _ _ _ ask) as world0.
 assert (hi:forall j,derives G (Le (nth j [n;D;k;E] Zero) (context_bound P))).
 { intro j;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G I (Succ (context_bound P)) Context [n;D;k;E] j ltac:(field world0)). }
 assert (hu:forall a b,derives G (offset P k d a b)->derives G (Le b (offset_bound P))).
 { intros a b sh;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;d;a;b] 3 sh). }
 pose (a:=fun i=>match i with 0=>V|1=>u|2=>E|3=>k|4=>I|_=>d end).
 assert (fits:forall i,i<6->derives G (Le (a i) (box P))).
 { intros [|[|[|[|[|[|i]]]]]] lt;cbn [a];try lia.
   all: first [solve [eapply transitive with (t:=offset_bound P);[first [exact (hu t u ltac:(field ask))|exact (hu A V ltac:(field ask))]|unfold box;ArithmeticFusedZeroSelection.pick]]|
     solve [eapply transitive with (t:=context_bound P);[first [exact (hi 2)|exact (hi 3)]|unfold box;ArithmeticFusedZeroSelection.pick]]|
     solve [eapply transitive with (t:=cap (Succ (context_bound P)));[field world0|unfold box;ArithmeticFusedZeroSelection.pick]]|
     solve [eapply transitive with (t:=amount P);[field world0|unfold box;ArithmeticFusedZeroSelection.pick]]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 6 G _ _ a fits prior) as r.
 rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in r;cbn [subst_term a] in r;exact (imp_elim _ _ _ r ask).
Defined.
Definition realized G P n D t A d I E u V (sc:derives G (scope P n D))
 (old:derives G (ArithmeticFusedFutureTyping.possible P n D t A d E u V))
 (bound:derives G (Le I (cap (Succ (context_bound P))))) (hp:derives G (valid (change P d I))):derives G (possible P n D t A d I Zero E u V).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old))) as pw.
 assert (base:derives G (ins P I n D Zero E)) by (eapply (ArithmeticTypedOffsetPrefix.realize _ (change P d I) n D E);[exact hp|exact sc|exact pw|field old]).
 unfold possible,world;repeat first [exact (ArithmeticTypingOffsetSetup.insertion_model _ (change P d I) hp)|exact bound|exact base|field pw|field old|apply and_intro].
Defined.
Definition ordinary_at G P n D t A d E u V (hp:derives G (valid P)) (sc:derives G (scope P n D))
 (prior:derives G (all P n D t A)) (old:derives G (ArithmeticFusedFutureTyping.possible P n D t A d E u V)):
 derives G (ty (out P) (Add n d) E u V).
Proof.
 pose proof (renaming _ _ Datatypes.S sc) as sd;rewrite fact_rename in sd.
 pose proof (renaming _ _ Datatypes.S prior) as ih;rewrite all_ren in ih.
 pose proof (renaming _ _ Datatypes.S old) as od;rewrite ArithmeticFusedFutureTyping.possible_ren in od.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct _ P d hp ltac:(field old))|].
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (use _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term D) (shift_term t) (shift_term A) (shift_term d) (Var 0) Zero);
 [apply under;exact ih|eapply realized;[apply under;exact sd|apply under;exact od|eapply and_left;apply here|eapply and_right;apply here]].
Defined.
Definition ordinary G P n D t A (hp:derives G (valid P)) (sc:derives G (scope P n D))
 (prior:derives G (all P n D t A)):derives G (ArithmeticFusedFutureTyping.all_prefixes P (out P) n D t A).
Proof.
 pose proof (push 4 (ArithmeticFusedFutureTyping.box P) G _ hp) as m;unfold raise in m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose proof (push 4 (ArithmeticFusedFutureTyping.box P) G _ sc) as sd;unfold raise in sd;rewrite fact_rename in sd.
 pose proof (push 4 (ArithmeticFusedFutureTyping.box P) G _ prior) as ih;unfold raise in ih;rewrite all_ren in ih.
 apply introduce,imp_intro;eapply (ordinary_at _ (up_parameters 4 P));[apply under;exact m|apply under;exact sd|apply under;exact ih|apply here].
Defined.
End ArithmeticFusedFutureInsertions.
Print Assumptions ArithmeticFusedFutureInsertions.use.
Print Assumptions ArithmeticFusedFutureInsertions.ordinary.
