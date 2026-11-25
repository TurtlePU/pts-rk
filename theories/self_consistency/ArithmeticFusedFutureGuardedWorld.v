(** Bounded worlds whose insertion fits the physically retained prefix and whose target preserves the original enclosure. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFiniteSetActions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetTransport ArithmeticTypingOffsetHeads ArithmeticOffsetContextData
 ArithmeticTypingOffsetModels ArithmeticOffsetContextSyntax ArithmeticOffsetContextParameters ArithmeticLeastModelSubstitution ArithmeticPositiveSyntax ArithmeticHornModelSubstitution ArithmeticDigitSubstitution ArithmeticContextInsertionBounds ArithmeticFusedFutureTyping ArithmeticFusedFutureEntry ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureInsertionEnvelope ArithmeticFixedOriginInterpretation ArithmeticNumericEnvelopes ArithmeticOffsetShiftEnvelopes ArithmeticOffsetContextBounds ArithmeticSuccessorDeductions ArithmeticFactTransport ArithmeticAdditionOrder ArithmeticOffsetContextInvariant ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticRawExponentBudget StructuralCodes.
Module ArithmeticFusedFutureGuardedWorld.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.

Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module I:=ArithmeticFusedFutureInsertions.ArithmeticFusedFutureInsertions.
Module B:=ArithmeticFusedFutureInsertionBinder.ArithmeticFusedFutureInsertionBinder.
Module R:=ArithmeticFusedFutureInsertionEnvelope.ArithmeticFusedFutureInsertionEnvelope.
Record parameters:=Parameters {core:>Q.parameters; root:term; reach:term; price:term}.
Implicit Type P:parameters.
Definition ren g P:=Parameters (Q.rename_parameters g P) (rename_term g (root P)) (rename_term g (reach P)) (rename_term g (price P)).
Definition sub g P:=Parameters (Q.subst_parameters g P) (subst_term g (root P)) (subst_term g (reach P)) (subst_term g (price P)).
Definition up0 n:=ren (fun i=>n+i).
Lemma ren_up n P g:ren (ArithmeticClauseRenaming.lift_many n g) (up0 n P)=up0 n (ren g P).
Proof. destruct P as [A N R B0];unfold up0,ren;cbn [core root reach price];f_equal;try apply Q.up_parameters_rename;try apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma sub_up n P g:sub (ArithmeticGroundHornSyntax.lifts n g) (up0 n P)=up0 n (sub g P).
Proof. unfold up0,sub,ren;cbn [core root reach price];f_equal;first [apply Q.up_parameters_subst|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma sub_assign n P a:sub (ArithmeticLocalAssignments.assign n a) (up0 n P)=P.
Proof. destruct P;unfold up0,sub,ren;cbn [core root reach price];f_equal;first [apply Q.parameters_assign|apply ArithmeticLocalAssignments.assign_up]. Qed.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation amb:=ArithmeticNumericEnvelopes.ambient.
Local Abbreviation exponent:=ArithmeticOffsetShiftEnvelopes.exponent.
Local Abbreviation valid:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation box P:=(I.box (core P)).
Local Abbreviation tr:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition room P:=And (Le (amb (amount P)) (seed P)) (Le (exponent (amount P) (price P) (price P)) (R.budget (seed P))).
(** Counting the inserted declarations as well as the retained cutoff lets
    the same destination fit when those two parts are combined at cutoff zero. *)
Definition guard P d n k X:=And (Le (Add (root P) k) n) (And (Le d (reach P)) (And (R.band (seed P) (Add d k) X) (room P))).
Definition world P d I0 n D k X:=And (guard P d n k X) (I.world P d I0 n D k X).
Definition possible P n D t A d I0 k X u V:=And (world P d I0 n D k X) (And (sh P k d t u) (sh P k d A V)).
Definition point P n D t A d I0 k X u V:=Imp (possible P n D t A d I0 k X u V) (ty (out P) (Add n d) X u V).
Definition all P n D t A:=alls 6 (box P) (point (up0 6 P) (up 6 n) (up 6 D) (up 6 t) (up 6 A) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma room_ren P g:rename_formula g (room P)=room (ren g P).
Proof. unfold room,R.budget,amb;cbn [rename_formula rename_term];rewrite ArithmeticNumericEnvelopes.exponent_rename,ArithmeticOffsetShiftEnvelopes.exponent_rename,ArithmeticFixedOriginInterpretation.seed_rename,?ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma room_sub P g:subst_formula g (room P)=room (sub g P).
Proof. unfold room,R.budget,amb;cbn [subst_formula subst_term];rewrite ArithmeticNumericEnvelopes.exponent_subst,ArithmeticOffsetShiftEnvelopes.exponent_subst,?ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma guard_ren P d n k X g:rename_formula g (guard P d n k X)=guard (ren g P) (tr g d) (tr g n) (tr g k) (tr g X).
Proof. unfold guard;cbn [rename_formula];rewrite R.band_ren,room_ren;reflexivity. Qed.
Lemma guard_sub P d n k X g:subst_formula g (guard P d n k X)=guard (sub g P) (subst_term g d) (subst_term g n) (subst_term g k) (subst_term g X).
Proof. unfold guard;cbn [subst_formula];rewrite R.band_sub,room_sub;reflexivity. Qed.
Lemma world_ren P d I0 n D k X g:rename_formula g (world P d I0 n D k X)=world (ren g P) (tr g d) (tr g I0) (tr g n) (tr g D) (tr g k) (tr g X).
Proof. unfold world;cbn [rename_formula];rewrite guard_ren,I.world_ren;reflexivity. Qed.
Lemma world_sub P d I0 n D k X g:subst_formula g (world P d I0 n D k X)=world (sub g P) (subst_term g d) (subst_term g I0) (subst_term g n) (subst_term g D) (subst_term g k) (subst_term g X).
Proof. unfold world;cbn [subst_formula];rewrite guard_sub,I.world_sub;reflexivity. Qed.
Lemma possible_ren P n D t A d I k E u V f:rename_formula f (possible P n D t A d I k E u V)=possible (ren f P) (tr f n) (tr f D) (tr f t) (tr f A) (tr f d) (tr f I) (tr f k) (tr f E) (tr f u) (tr f V).
Proof. unfold possible;cbn [rename_formula];rewrite world_ren,!ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma possible_sub P n D t A d I k E u V f:subst_formula f (possible P n D t A d I k E u V)=possible (sub f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f I) (subst_term f k) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold possible;cbn [subst_formula];rewrite world_sub,!ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma point_ren P n D t A d I k E u V f:rename_formula f (point P n D t A d I k E u V)=point (ren f P) (tr f n) (tr f D) (tr f t) (tr f A) (tr f d) (tr f I) (tr f k) (tr f E) (tr f u) (tr f V).
Proof. unfold point;cbn [rename_formula];rewrite possible_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma point_sub P n D t A d I k E u V f:subst_formula f (point P n D t A d I k E u V)=point (sub f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f d) (subst_term f I) (subst_term f k) (subst_term f E) (subst_term f u) (subst_term f V).
Proof. unfold point;cbn [subst_formula];rewrite possible_sub,ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma all_ren P n D t A f:rename_formula f (all P n D t A)=all (ren f P) (tr f n) (tr f D) (tr f t) (tr f A).
Proof. unfold all;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma all_sub P n D t A f:subst_formula f (all P n D t A)=all (sub f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof. unfold all;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma all_bounded P n D t A:bounded (all P n D t A).
Proof. unfold all,point,possible,world,guard,room,R.band,ArithmeticRawExponentBudget.result,ArithmeticPairEnvelope.envelope;
 apply alls_bounded;repeat first [apply I.table_bounded|apply ArithmeticOffsetContextData.insertion_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply bounded_imp|apply bounded_and|constructor]. Qed.
Definition use G P n D t A d I k E u V (prior:derives G (all P n D t A)) (ask:derives G (possible P n D t A d I k E u V)):derives G (ty (out P) (Add n d) E u V).
Proof.
 pose proof (and_left _ _ _ ask) as world0.
 assert (hi:forall j,derives G (Le (nth j [n;D;k;E] Zero) (context_bound P))).
 { intro j;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G I (Succ (context_bound P)) Context [n;D;k;E] j ltac:(field (and_right _ _ _ world0))). }
 assert (hu:forall a b,derives G (sh P k d a b)->derives G (Le b (offset_bound P))).
 { intros a b sh;apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;d;a;b] 3 sh). }
 pose (a:=fun i=>match i with 0=>V|1=>u|2=>E|3=>k|4=>I|_=>d end).
 assert (fits:forall i,i<6->derives G (Le (a i) (box P))).
 { intros [|[|[|[|[|[|i]]]]]] lt;cbn [a];try lia.
   all: first [solve [eapply transitive with (t:=offset_bound P);[first [exact (hu t u ltac:(field ask))|exact (hu A V ltac:(field ask))]|unfold box;ArithmeticFusedZeroSelection.pick]]|
     solve [eapply transitive with (t:=context_bound P);[first [exact (hi 2)|exact (hi 3)]|unfold box;ArithmeticFusedZeroSelection.pick]]|
     solve [eapply transitive with (t:=cap (Succ (context_bound P)));[field (and_right _ _ _ world0)|unfold box;ArithmeticFusedZeroSelection.pick]]|
     solve [eapply transitive with (t:=amount P);[field (and_right _ _ _ world0)|unfold box;ArithmeticFusedZeroSelection.pick]]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 6 G _ _ a fits prior) as r.
 rewrite point_sub,sub_assign,!ArithmeticLocalAssignments.assign_up in r;cbn [subst_term a] in r;exact (imp_elim _ _ _ r ask).
Defined.

Definition enter G P n d k E (base:derives G (Le (root P) n)) (off0:derives G (Eq k Zero)) (limit:derives G (Le d (reach P))) (price0:derives G (room P)) (small:derives G (Le E (seed P))):derives G (guard P d n k E).
Proof. unfold guard;apply and_intro;[|apply and_intro;[exact limit|apply and_intro;[apply R.enter,small|exact price0]]].
 eapply left_equality;[apply symmetry;eapply ArithmeticEquality.transitivity;[apply addition;[apply eq_reflexivity|exact off0]|apply arithmetic,addition_zero]|exact base]. Defined.
Definition lift G P d I0 n D k E A A' (hp:derives G (valid P)) (w:derives G (world P d I0 n D k E))
 (next:derives G (I.world P d I0 (Succ n) (binary StructuralCodes.GExtend D A) (Succ k) (binary StructuralCodes.GExtend E A')))
 (sc:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [Succ n;binary StructuralCodes.GExtend D A]))
 (sh0:derives G (sh P k d A A')) (bn:derives G (Le n (price P))) (ba:derives G (Le A (price P))):
 derives G (world P d I0 (Succ n) (binary StructuralCodes.GExtend D A) (Succ k) (binary StructuralCodes.GExtend E A')).
Proof. pose (Q0:=ArithmeticTypingOffsetReamount.at_amount P d I0). pose proof (and_left _ _ _ w) as g;pose proof (and_right _ _ _ w) as world0.
 pose proof (B.admissible _ _ _ _ _ _ _ _ hp world0) as hq. pose proof (ArithmeticTypingOffsetSetup.context_conditions _ Q0 hq) as hc.
 assert (ax:derives G (ArithmeticPairEnvelope.envelope (exponent d n A) A')).
 { eapply (ArithmeticOffsetContextBounds.offset_envelope G (contexts Q0) n k A A');[exact hc|exact (ArithmeticTypingOffsetTransport.cutoff G Q0 n D k E hq ltac:(field world0))|eapply ArithmeticOffsetContextBounds.declaration;[exact hc|exact sc]|exact sh0]. }
 unfold world;apply and_intro;[|exact next]. unfold guard;apply and_intro.
 - eapply left_equality;[apply symmetry;apply arithmetic,addition_successor|apply ArithmeticSuccessorDeductions.successor_monotone;field g].
 - apply and_intro;[field g|apply and_intro;[|field g]]. eapply R.widen with (k:=Succ (Add d k));[eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive]|].
   apply R.extend;[field g|].
   eapply ArithmeticCallEnvelope.enlarge;[|exact ax];eapply transitive;[|field g].
   apply ArithmeticOffsetShiftEnvelopes.monotone;[field world0|exact bn|exact ba].
Defined.
End ArithmeticFusedFutureGuardedWorld.
Print Assumptions ArithmeticFusedFutureGuardedWorld.use.
Print Assumptions ArithmeticFusedFutureGuardedWorld.lift.
