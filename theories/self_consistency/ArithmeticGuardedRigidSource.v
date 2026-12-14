(** Rigid children discharge the original beta-source application directly.
    Its observation window supplies both child computations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticTypedSourceImages ArithmeticTypedSourceParallelContractum
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticSelectedSourceHistories ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticSourceTypedEndpoint ArithmeticCapturedSourceApplication ArithmeticCapturedDependentApplication ArithmeticGuardedJointNeutralRule ArithmeticGuardedRigidHistory
 ArithmeticFusedHigherSelectedLeaf ArithmeticReadbackParallelLeaves ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax.
Module ArithmeticGuardedRigidSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation app:=(binary TApp). Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation ni:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation leaf:=ArithmeticReadbackParallelLeaves.leaf. Local Abbreviation rigid:=ArithmeticFusedHigherSelectedLeaf.rigid.
Inductive head:=Product (A B:term)|Atom (variable:bool)(name:term).
Definition keeps t sh:=match sh with Product A B=>Eq t (binary TPi A B)|Atom v a=>And (Eq t(leaf v a))(rigid v a) end.
Definition moved_head g sh:=match sh with Product A B=>Product (rn g A)(rn g B)|Atom v a=>Atom v (rn g a) end.
Lemma keeps_ren t sh g:rename_formula g (keeps t sh)=keeps (rn g t)(moved_head g sh).
Proof. destruct sh as [A B|[] a];cbn [keeps moved_head rename_formula rigid Not];first [rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity|rewrite ArithmeticReadbackParallelLeaves.leaf_rename;reflexivity]. Qed.
Definition neutral G p n t x u r L sh (P:derives G (frame p))(E:derives G (keeps t sh))(H:derives G (next0 p n t x L r u)):derives G (Not(ni u)).
Proof. destruct sh as [A B|v a];[exact (ArithmeticGuardedRigidHistory.product G p n t A B x u r L P E H)|
 exact (ArithmeticGuardedRigidHistory.atom G p n t x u r L v a P (and_left _ _ _ E)(and_right _ _ _ E) H)]. Qed.
Definition selected (operator:bool) f a:term:=if operator then f else a.
Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) (operator:bool) G e a b c r d i k w p wa wc wt wx v q j h u z f arg sh
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))
 (H:derives G (keeps (selected operator f arg) sh))(pos:derives G (Le (Succ Zero)(p 12))):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 assert (nt:derives G (ArithmeticHereditaryNormalSyntax.normal (at_model w)(Succ(p 2))(wt 7))).
 { destruct O as [[tr ori bg rr da dc dt dx] gr di fr ht hc].
   eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt. }
 eapply (ArithmeticSourceBetaApplicationParts.with_children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wt 7) f arg _ O nt E).
 intros J g q0 F V I K m ready0 hf ha;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as eq0;cbn [rename_formula] in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose proof (m _ H) as keep;rewrite keeps_ren in keep.
 pose (fr:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ ready0).
 destruct operator.
 - eapply imp_elim;[exact (ArithmeticCapturedDependentApplication.ordinary children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg) q0 F V I K o1 eq0 ready0 hf ha)|
 eapply neutral;[exact fr|exact keep|eapply and_right;exact hf]].
 - eapply (ArithmeticGuardedJointNeutralRule.application children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg) q0 F V I K o1 eq0 ready0 hf ha (m _ pos)).
   eapply neutral;[exact fr|exact keep|eapply and_right;exact ha].
Qed.
End ArithmeticGuardedRigidSource.
Print Assumptions ArithmeticGuardedRigidSource.application.
