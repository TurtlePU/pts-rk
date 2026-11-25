(** Typed worker packets at future contexts supply the bounded Kripke typing
    of a computed term. Both operations of the literal joint result are
    compared with their root results using the same offset environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitSubstitution ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticFactTransport
 ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetScopedFunctionality
 ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix
 ArithmeticFixedOriginInterpretation ArithmeticFusedFutureTyping ArithmeticFusedFutureNaturality ArithmeticFusedFutureInduction.
Module ArithmeticFusedFutureSibling.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation nr:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation nu:=ArithmeticHereditaryNormalSetup.up_parameters.
Local Abbreviation kr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation ku:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation lu:=ArithmeticOffsetEnvironmentSetup.up_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation pu:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation kw:=ArithmeticHereditaryNaturalitySetup.worker_bound.
Local Abbreviation kt:=ArithmeticHereditaryNaturalitySetup.worker_table.
Local Abbreviation eb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation h:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation prefix:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation mapenv:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation possible:=ArithmeticFusedFutureTyping.possible.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation result:=ArithmeticTypedReplacementSyntax.result.
Local Abbreviation pair:=ArithmeticTypedReplacementSyntax.point.
Local Abbreviation origin:=ArithmeticFusedFutureInduction.start.
Local Abbreviation avail:=ArithmeticFusedFutureInduction.available.
Local Abbreviation models:=ArithmeticFusedFutureNaturality.aligned.
Local Abbreviation box:=ArithmeticFusedFutureTyping.box.
Local Abbreviation ob P:=(ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions P)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition basis K L P r n E t s:=And (origin K L P (h P) r n E t s) (avail K L (h P) r n E t).
Lemma basis_ren K L P r n E t s g:rename_formula g (basis K L P r n E t s)=basis (kr g K) (lr g L) (pr g P) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g t) (rename_term g s).
Proof. unfold basis;cbn [rename_formula];rewrite ArithmeticFusedFutureInduction.start_ren,ArithmeticFusedFutureInduction.available_ren;reflexivity. Qed.
Definition agrees G K L P r n E t s d F y z (M:derives G (basis K L P r n E t s)) (B:derives G (Le d (h P))) (F0:derives G (mapenv L d E F))
 (R:derives G (ArithmeticFusedFutureNaturality.run K r (Add n d) F t y)) (Z:derives G (off P Zero d s z)):derives G (Eq y z).
Proof. assert (A:derives G (origin K L P (h P) r n E t s)) by (get M).
 assert (KM:derives G (models K L P)) by (get A).
 eapply (ArithmeticOffsetScopedFunctionality.unique _ (ArithmeticTypingOffsetParameters.substitutions P) n Zero d s y z);
 [eapply ArithmeticTypingOffsetModels.substitution_conditions;get KM|eapply transitive;[exact B|get A]|apply zero|get A|
 eapply (ArithmeticFusedFutureInduction.compare_at _ K L P (h P) r n E t s d F);[exact A|get M|exact B|apply and_intro;assumption]|exact Z].
Defined.
Definition entry G K L P O J r k C n D E t A s a d X F u V y Y (S:derives G (basis K L P r n E t s)) (T:derives G (basis K L P r n E A a))
 (W:derives G (possible P n D s a d X u V)) (Z:derives G (mapenv L d E F)) (O0:derives G (pair O J (kw K) (kt K) r k C (Add n d) X F t A y Y)):derives G (typed J (Add n d) X u V).
Proof. assert (et:derives G (Eq y u)) by (eapply (agrees _ K L P r n E t s d F);[exact S|get W|exact Z|get O0|get W]).
 assert (ea:derives G (Eq Y V)) by (eapply (agrees _ K L P r n E A a d F);[exact T|get W|exact Z|get O0|get W]).
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ O0)))];
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact et|split;[exact ea|exact tt]]]].
Defined.
Definition from_packet G K L P O J B r k C n D E t A s a d X F u V (S:derives G (basis K L P r n E t s)) (T:derives G (basis K L P r n E A a))
 (W:derives G (possible P n D s a d X u V)) (Z:derives G (mapenv L d E F)) (O0:derives G (result O J B (kw K) (kt K) r k C (Add n d) X F t A)):derives G (typed J (Add n d) X u V).
Proof.
 pose proof (push 2 B G _ S) as PS;unfold raise in PS;rewrite basis_ren in PS.
 pose proof (push 2 B G _ T) as PT;unfold raise in PT;rewrite basis_ren in PT.
 pose proof (push 2 B G _ W) as PW;unfold raise in PW;rewrite ArithmeticFusedFutureTyping.possible_ren in PW.
 pose proof (push 2 B G _ Z) as PZ;unfold raise in PZ;rewrite ArithmeticOffsetEnvironmentSyntax.mapped_rename in PZ.
 eapply (eliminate 2 B);[|exact O0];unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (entry _ (ku 2 K) (lu 2 L) (pu 2 P) (nu 2 O) (nu 2 J) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 A)
 (up 2 s) (up 2 a) (up 2 d) (up 2 X) (up 2 F) (up 2 u) (up 2 V) (Var 1) (Var 0));
 [apply under;exact PS|apply under;exact PT|apply under;exact PW|apply under;exact PZ|apply here].
Defined.
Definition packet K L O J B r k C n E t A d X:=BEx (eb L) (And (mapenv (lr Datatypes.S L) (shift_term d) (shift_term E) (Var 0))
 (result (nr Datatypes.S O) (nr Datatypes.S J) (shift_term B) (shift_term (kw K)) (shift_term (kt K)) (shift_term r) (shift_term k) (shift_term C)
 (Add (shift_term n) (shift_term d)) (shift_term X) (Var 0) (shift_term t) (shift_term A))).
Lemma packet_ren K L O J B r k C n E t A d X g:rename_formula g (packet K L O J B r k C n E t A d X)=packet (kr g K) (lr g L) (nr g O) (nr g J) (rename_term g B) (rename_term g r) (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g E) (rename_term g t) (rename_term g A) (rename_term g d) (rename_term g X).
Proof. unfold packet,BEx;cbn [rename_formula rename_term];rewrite ArithmeticOffsetEnvironmentSyntax.mapped_rename,ArithmeticTypedReplacementSyntax.result_rename,ArithmeticOffsetEnvironmentSetup.parameters_shift,!ArithmeticHereditaryNormalSetup.parameters_shift;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition selected G K L P O J B r k C n D E t A s a d X u V (S:derives G (basis K L P r n E t s)) (T:derives G (basis K L P r n E A a))
 (W:derives G (possible P n D s a d X u V)) (O0:derives G (packet K L O J B r k C n E t A d X)):derives G (typed J (Add n d) X u V).
Proof.
 pose proof (renaming _ _ Datatypes.S S) as PS;rewrite basis_ren in PS.
 pose proof (renaming _ _ Datatypes.S T) as PT;rewrite basis_ren in PT.
 pose proof (renaming _ _ Datatypes.S W) as PW;rewrite ArithmeticFusedFutureTyping.possible_ren in PW.
 eapply ex_elim;[exact O0|];unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply (from_packet _ (kr Datatypes.S K) (lr Datatypes.S L) (pr Datatypes.S P) (nr Datatypes.S O) (nr Datatypes.S J) (shift_term B) (shift_term r) (shift_term k) (shift_term C)
 (shift_term n) (shift_term D) (shift_term E) (shift_term t) (shift_term A) (shift_term s) (shift_term a) (shift_term d) (shift_term X) (Var 0) (shift_term u) (shift_term V));
 [apply under;exact PS|apply under;exact PT|apply under;exact PW|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
Definition world P n D d X:=And (Le d (h P)) (And (Le X (seed P)) (prefix P n D d X)).
Definition request K L P O J B r k C n D E t A d X:=Imp (world P n D d X) (packet K L O J B r k C n E t A d X).
Definition worlds K L P O J B r k C n D E t A:=alls 2 (box P) (request (ku 2 K) (lu 2 L) (pu 2 P) (nu 2 O) (nu 2 J) (up 2 B) (up 2 r)
 (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 A) (Var 1) (Var 0)).
Lemma world_ren P n D d X g:rename_formula g (world P n D d X)=world (pr g P) (rename_term g n) (rename_term g D) (rename_term g d) (rename_term g X).
Proof. unfold world;cbn [rename_formula];rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticFixedOriginInterpretation.seed_rename;reflexivity. Qed.
Lemma request_ren K L P O J B r k C n D E t A d X g:rename_formula g (request K L P O J B r k C n D E t A d X)=request (kr g K) (lr g L) (pr g P) (nr g O) (nr g J)
 (rename_term g B) (rename_term g r) (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g D) (rename_term g E) (rename_term g t) (rename_term g A) (rename_term g d) (rename_term g X).
Proof. unfold request;cbn [rename_formula];rewrite world_ren,packet_ren;reflexivity. Qed.
Lemma worlds_ren K L P O J B r k C n D E t A g:rename_formula g (worlds K L P O J B r k C n D E t A)=worlds (kr g K) (lr g L) (pr g P) (nr g O) (nr g J)
 (rename_term g B) (rename_term g r) (rename_term g k) (rename_term g C) (rename_term g n) (rename_term g D) (rename_term g E) (rename_term g t) (rename_term g A).
Proof. unfold worlds;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,request_ren,ArithmeticHereditaryNaturalitySetup.up_parameters_rename,ArithmeticOffsetEnvironmentSetup.up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticHereditaryNormalSetup.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Local Lemma liftL P g:ArithmeticOffsetEnvironmentSetup.subst_parameters (lift_subst g) (lr Datatypes.S P)=lr Datatypes.S (ArithmeticOffsetEnvironmentSetup.subst_parameters g P).
Proof. exact (ArithmeticOffsetEnvironmentSetup.up_parameters_subst 1 P g). Qed.
Local Lemma liftN P g:ArithmeticHereditaryNormalSetup.subst_parameters (lift_subst g) (nr Datatypes.S P)=nr Datatypes.S (ArithmeticHereditaryNormalSetup.subst_parameters g P).
Proof. exact (ArithmeticHereditaryNormalSetup.up_parameters_subst 1 P g). Qed.
Lemma packet_sub K L O J B r k C n E t A d X g:subst_formula g (packet K L O J B r k C n E t A d X)=packet (ArithmeticHereditaryNaturalitySetup.subst_parameters g K)
 (ArithmeticOffsetEnvironmentSetup.subst_parameters g L) (ArithmeticHereditaryNormalSetup.subst_parameters g O) (ArithmeticHereditaryNormalSetup.subst_parameters g J) (subst_term g B) (subst_term g r) (subst_term g k) (subst_term g C) (subst_term g n) (subst_term g E) (subst_term g t) (subst_term g A) (subst_term g d) (subst_term g X).
Proof. unfold packet,BEx;cbn [subst_formula subst_term];rewrite ArithmeticOffsetEnvironmentSyntax.mapped_subst,ArithmeticTypedReplacementSyntax.result_subst,liftL,!liftN;cbn [subst_term];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma request_sub K L P O J B r k C n D E t A d X g:subst_formula g (request K L P O J B r k C n D E t A d X)=request (ArithmeticHereditaryNaturalitySetup.subst_parameters g K)
 (ArithmeticOffsetEnvironmentSetup.subst_parameters g L) (ArithmeticTypingOffsetParameters.subst_parameters g P) (ArithmeticHereditaryNormalSetup.subst_parameters g O) (ArithmeticHereditaryNormalSetup.subst_parameters g J)
 (subst_term g B) (subst_term g r) (subst_term g k) (subst_term g C) (subst_term g n) (subst_term g D) (subst_term g E) (subst_term g t) (subst_term g A) (subst_term g d) (subst_term g X).
Proof. unfold request,world;cbn [subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,packet_sub;reflexivity. Qed.
Definition use_world G K L P O J B r k C n D E t A d X (H:derives G (worlds K L P O J B r k C n D E t A)) (W:derives G (world P n D d X)):
 derives G (packet K L O J B r k C n E t A d X).
Proof. pose (v:=fun i=>match i with 0=>X|_=>d end).
 assert (BA:forall i,i<2->derives G (Le (v i) (box P))).
 { intros [|[|i]] Hi;cbn [v];try lia.
   - eapply transitive;[get W|unfold box;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive;[get W|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ v BA H) as I.
 rewrite request_sub,ArithmeticHereditaryNaturalitySetup.parameters_assign,ArithmeticOffsetEnvironmentSetup.parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,
 !ArithmeticHereditaryNormalSetup.parameters_assign,!ArithmeticLocalAssignments.assign_up in I;cbn [subst_term] in I;exact (imp_elim _ _ _ I W).
Defined.
Definition promise G K L P O J B r k C n D E t A s a (S:derives G (basis K L P r n E t s)) (T:derives G (basis K L P r n E A a))
 (R:derives G (worlds K L P O J B r k C n D E t A)):derives G (ArithmeticFusedFutureTyping.all_prefixes P J n D s a).
Proof. pose (W:=box P).
 pose proof (push 4 W G _ S) as PS;unfold raise in PS;rewrite basis_ren in PS.
 pose proof (push 4 W G _ T) as PT;unfold raise in PT;rewrite basis_ren in PT.
 pose proof (push 4 W G _ R) as PR;unfold raise in PR;rewrite worlds_ren in PR.
 apply introduce,imp_intro;eapply (selected _ (ku 4 K) (lu 4 L) (pu 4 P) (nu 4 O) (nu 4 J) (up 4 B) (up 4 r) (up 4 k) (up 4 C) (up 4 n) (up 4 D) (up 4 E) (up 4 t)
 (up 4 A) (up 4 s) (up 4 a) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PS|apply under;exact PT|apply here|].
 eapply (use_world _ (ku 4 K) (lu 4 L) (pu 4 P) (nu 4 O) (nu 4 J) (up 4 B) (up 4 r) (up 4 k) (up 4 C) (up 4 n) (up 4 D) (up 4 E) (up 4 t) (up 4 A));
 [apply under;exact PR|unfold world;apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_left;eapply and_right;apply here|eapply and_left;do 2 eapply and_right;apply here]]].
Defined.
End ArithmeticFusedFutureSibling.
Print Assumptions ArithmeticFusedFutureSibling.promise.
