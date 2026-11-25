(** The type of every ambient declaration is shared by the initial argument
    and the body beneath the beta binder. Their copied result therefore
    selects the same grade whenever this variable occurs in it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedDeclarations ArithmeticSelectedDeclarationTransport ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedContractumStamps ArithmeticTypedGuardedContractum ArithmeticGuardedContractumAmbient ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors.
Module ArithmeticTypedContractumDeclarations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation width:=ArithmeticRankStampWitness.width.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation candidates:=ArithmeticGuardedContractumAmbient.all.
Local Abbreviation lift_slots:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation select_for:=ArithmeticSelectedStampWitness.choose.
Local Abbreviation decl:=ArithmeticSelectedDeclarations.tracks.
Local Abbreviation own:=ArithmeticTypedGuardedContractum.observers.
Definition point F n D t l V Q i g:=Imp (And (Le i n) (decl F n D i g)) (sel Q V n i t l g).
Definition all F B n D t l V Q:=ArithmeticBoundedQuantifierBlocks.alls 2 B (point (ArithmeticTypingOffsetParameters.up_parameters 2 F) (up 2 n) (up 2 D) (up 2 t) (up 2 l) (up 2 V) (up 2 Q) (Var 1) (Var 0)).
Lemma point_ren F n D t l V Q i g f:rename_formula f (point F n D t l V Q i g)=point (ArithmeticTypingOffsetParameters.rename_parameters f F) (rn f n) (rn f D) (rn f t) (rn f l) (rn f V) (rn f Q) (rn f i) (rn f g).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticSelectedDeclarations.tracks_ren,ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Lemma point_sub F n D t l V Q i g f:subst_formula f (point F n D t l V Q i g)=point (ArithmeticTypingOffsetParameters.subst_parameters f F) (st f n) (st f D) (st f t) (st f l) (st f V) (st f Q) (st f i) (st f g).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticSelectedDeclarations.tracks_sub,ArithmeticSelectedStampProgram.selected_subst;reflexivity. Qed.
Lemma all_ren F B n D t l V Q f:rename_formula f (all F B n D t l V Q)=all (ArithmeticTypingOffsetParameters.rename_parameters f F) (rn f B) (rn f n) (rn f D) (rn f t) (rn f l) (rn f V) (rn f Q).
Proof. unfold all;rewrite all_block_rename,point_ren,!up_rename,ArithmeticTypingOffsetParameters.up_parameters_rename;reflexivity. Qed.
Lemma all_sub F B n D t l V Q f:subst_formula f (all F B n D t l V Q)=all (ArithmeticTypingOffsetParameters.subst_parameters f F) (st f B) (st f n) (st f D) (st f t) (st f l) (st f V) (st f Q).
Proof. unfold all;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up,ArithmeticTypingOffsetParameters.up_parameters_subst;reflexivity. Qed.
Lemma all_bounded F B n D t l V Q:bounded (all F B n D t l V Q).
Proof. apply alls_bounded;unfold point;repeat first [apply bounded_and|apply bounded_imp|apply ArithmeticSelectedDeclarations.tracks_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition shared G X W R s l h b d i g (M:derives G (ArithmeticSelectedStampLeaves.ready X)) (D:derives G (ArithmeticTypedContractumStamps.window (obs X) s))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h))
 (LT:derives G (payload X (Succ(s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 9) b d))
 (I:derives G (Le i (s 0))) (BG:derives G (Le g (width (obs X)))) (TR:derives G (decl (prefixes X) (s 0) (s 1) i g)):
 derives G (ArithmeticGuardedContractumAmbient.premise (ArithmeticTypedContractumStamps.slots X W R s l h b d) (own X) i g).
Proof.
 pose (Y:=obs X);pose (F:=prefixes X);assert (body:derives G (typing Y (Succ (s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 7))) by get D.
 assert (w:derives G (Le (Succ i) (width Y))) by (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact I|apply ArithmeticRankStampNodes.width_le;exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 0 body)]).
 assert (TR':derives G (decl F (Succ(s 0)) (binary GExtend (s 1) (s 2)) (Succ i) g)).
 { eapply (ArithmeticSelectedDeclarationTransport.extend G F Y (s 0) (s 1) i g (s 2) (s 3) (s 4) (s 6) (s 7));[get M|exact TR|get D|get D|exact body]. }
 apply and_intro;[apply zero|apply and_intro;[exact I|apply and_intro;[apply ArithmeticRankStampNodes.capacity;exact BG|apply and_intro]]].
 - eapply (select_for _ X (s 0) (s 1) (s 5) l i g);[do 2 eapply and_right;exact LX|eapply transitive;[apply ArithmeticOrderDeductions.successor_right,reflexive|exact w]|exact BG|exact I|exact TR].
 - eapply (select_for _ X (Succ(s 0)) (binary GExtend (s 1) (s 2)) (s 6) b (Succ i) g);[do 2 eapply and_right;exact LT|exact w|exact BG|apply ArithmeticSuccessorDeductions.successor_monotone;exact I|exact TR'].
Qed.
Definition choose G s o V Q l i g (C:derives G (candidates s o V Q l)) (P:derives G (ArithmeticGuardedContractumAmbient.premise s o i g)):derives G (sel Q V (s 26) i (s 36) l g).
Proof.
 pose (a:=fun j:nat=>match j with 0=>g|_=>i end).
 assert (bb:forall j,j<2->derives G (Le (a j) (Add (s 26) (s 0)))).
 { intros [|[|j]] z;[eapply transitive;[eapply and_left;do 2 eapply and_right;exact P|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[eapply and_left;eapply and_right;exact P|apply ArithmeticAdditionCancellation.extend_right]|lia]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ a bb C) as y;rewrite ArithmeticGuardedContractumAmbient.point_sub,!ArithmeticLocalAssignments.assign_up in y.
 rewrite (ArithmeticGuardedContractumAmbient.point_ext _ _ s o _ _ _ _ _ (fun j=>ArithmeticLocalAssignments.assign_up 2 a (s j)) (fun j=>ArithmeticLocalAssignments.assign_up 2 a (o j))) in y;exact (imp_elim _ _ _ y P).
Defined.
Theorem collect G X W R s l h b d V Q a (M:derives G (ArithmeticSelectedStampLeaves.ready X)) (D:derives G (ArithmeticTypedContractumStamps.window (obs X) s))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h))
 (LT:derives G (payload X (Succ(s 0)) (binary GExtend (s 1) (s 2)) (s 6) (s 9) b d))
 (A:derives G (candidates (ArithmeticTypedContractumStamps.slots X W R s l h b d) (own X) V Q a)):
 derives G (all (prefixes X) (width (obs X)) (s 0) (s 1) (s 10) a V Q).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?D0::?J) _=>pose (f:=fun j=>2+j);pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (width (obs X)) D0);pose proof (here J D0) as v end.
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (m _ D) as dd;rewrite ArithmeticTypedContractumStamps.window_ren in dd.
 pose proof (m _ LX) as xx;rewrite payload_ren in xx;pose proof (m _ LT) as tt0;rewrite payload_ren,ArithmeticBinaryConstructors.binary_rename in tt0.
 pose proof (m _ A) as aa;rewrite ArithmeticGuardedContractumAmbient.all_ren in aa.
 pose (p:=ArithmeticTypedContractumStamps.slots X W R s l h b d);pose (p':=ArithmeticTypedContractumStamps.slots (ren f X) (rn f W) (rn f R) (lift_slots f s) (rn f l) (rn f h) (rn f b) (rn f d)).
 eapply (choose _ (lift_slots f p) (lift_slots f (own X)) (rn f V) (rn f Q) (rn f a) (Var 1) (Var 0) aa).
 match goal with |-derives ?J _=>change (derives J (ArithmeticGuardedContractumAmbient.premise p' (own (ren f X)) (Var 1) (Var 0))) end.
 eapply (shared _ (ren f X) (rn f W) (rn f R) (lift_slots f s) (rn f l) (rn f h) (rn f b) (rn f d));[exact mm|exact dd|exact xx|exact tt0|eapply and_left;exact v| |eapply and_right;exact v].
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (width (obs X)) G 0 ltac:(lia)).
Qed.
End ArithmeticTypedContractumDeclarations.
Print Assumptions ArithmeticTypedContractumDeclarations.collect.
