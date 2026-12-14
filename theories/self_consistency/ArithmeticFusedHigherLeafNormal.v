(** A lambda returning a sort or a variable has a normal subject at every
    remaining history length. The selected-variable case follows the
    argument history. Each other case keeps its actual scoped leaf. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalConstructors ArithmeticFusedZeroBinderPrice ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticProjectedRawInput ArithmeticReadbackParallelLeaves ArithmeticParallelPassObservation ArithmeticParallelPassEffect ArithmeticParallelPassViewSyntax
 ArithmeticTypedSourceParallelContractum ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax ArithmeticApplicationResidualCases ArithmeticCapturedArgumentEndpoint ArithmeticCapturedLambdaProjection
 ArithmeticFusedSymbolicPlateauSweep ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticRankedSubstitutionVariable ArithmeticOperationLeaves ArithmeticGuardedCapturedNeutralNormal.
Module ArithmeticFusedHigherLeafNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation leaf:=ArithmeticReadbackParallelLeaves.leaf.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation lam:=(binary TLam). Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation room:=ArithmeticGuardedCapturedNeutralNormal.room. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac lift m h name law:=pose proof (m _ h) as name;rewrite law in name.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition price (mode:bool) n t:=ArithmeticNormalizedProgram.query (if mode then ArithmeticNormalizedProgram.Normal else ArithmeticNormalizedProgram.AtomicNormal) [n;t].
Lemma price_sub mode n t h:subst_term h (price mode n t)=price mode (subst_term h n)(subst_term h t).
Proof. unfold price,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Definition pay G mode Q v n t (r:derives G (room Q v n t)):derives G (Le (price mode n t)(normal_bound Q)).
Proof.
 pose (bb:=and_right _ _ _ (and_right _ _ _ r)).
 eapply transitive;[exact (ArithmeticFusedZeroBinderPrice.two (price mode) _ (price_sub mode) eq_refl G n t (it 301 v)(and_left _ _ _ bb)(and_right _ _ _ bb))|].
 rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive with (t:=it 3413 v);[apply ArithmeticTermTowerBounds.height_monotone;destruct mode;vm_compute;lia|eapply and_left;eapply and_right;exact r].
Qed.
Definition scoped_leaf G Q v n u x variable a (mq:derives G (conditions Q))(r:derives G (room Q v n u))(sx:sc G n x)
 (ex:derives G (Eq x (leaf variable a)))(eu:derives G (Eq u (leaf variable a))):derives G (nf Q n u).
Proof.
 pose (sl:=leaf variable a);pose (bb:=and_right _ _ _ (and_right _ _ _ r)).
 assert (rr:derives G (room Q v n sl)) by (unfold room,ArithmeticGuardedCapturedNeutralNormal.room;apply and_intro;[eapply and_left;exact r|apply and_intro;[eapply and_left;eapply and_right;exact r|apply and_intro;[eapply and_left;exact bb|eapply left_equality;[exact eu|eapply and_right;exact bb]]]]).
 assert (sx0:sc G n sl) by (destruct sx as [W [R [m s]]];exists W,R;split;[exact m|eapply ArithmeticFactTransport.transport;[|exact s];eqs]).
 assert (raw:derives G (fact (syntax_table Q)(Succ(syntax_bound Q)) Scope [n;sl])).
 { eapply (ArithmeticProjectedRawInput.small G _ _ n sl (it 301 v));[exact (original_model _ _ mq)|exact sx0|apply successor_right;eapply and_left;exact bb|apply successor_right;eapply left_equality;[exact eu|eapply and_right;exact bb]|].
   eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone (153+301) 3413);lia|eapply and_left;exact r]]. }
 assert (norm:derives G (nf Q n sl)).
 { eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ mq)|eapply (ArithmeticNormalConstructors.leaf _ variable);[exact (normal_model _ _ mq)|exact raw|exact (pay _ false _ _ _ _ rr)]|exact (pay _ true _ _ _ _ rr)]. }
 pose (back:=symmetry _ _ _ eu);eapply ArithmeticFactTransport.transport;[|exact norm];eqs.
Qed.
Definition pinned G p n x u k variable a (pm:derives G (frame p))(h:derives G (pre (p 0)(p 5)n x u k))(e:derives G (Eq x(leaf variable a))):derives G (Eq u (leaf variable a)).
Proof.
 eapply (ArithmeticCapturedArgumentEndpoint.open_path G p n x u k);[exact h|];intros J g L m path;cbn [rename_formula];rewrite ArithmeticReadbackParallelLeaves.leaf_rename.
 pose proof (m _ e) as ee;cbn [rename_formula] in ee;rewrite ArithmeticReadbackParallelLeaves.leaf_rename in ee. lift m pm fm frame_rename.
 pose (fixed:=ArithmeticFusedSymbolicPlateauSweep.rename_history J (ren g p) _ _ _ _ _ _ _ ee (eq_reflexivity _ _) path).
 eapply (ArithmeticReadbackParallelLeaves.digit J (ren g p) _ variable (rn g a) _ _ L Zero);[exact fm|exact fixed|apply zero|eapply ArithmeticNormalHistorySyntax.initial;exact fixed].
Qed.
Definition terminal G v p n f F r A variable a X (M:derives G (frame (shr v p)))(E:derives G (Eq f (lam A (leaf variable a))))
 (P:derives G (pre ((shr v p) 0)((shr v p) 5)n f F r))(use:forall J g ann,mv G J g->derives J (Eq (rn g F)(lam ann (leaf variable (rn g a))))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticCapturedLambdaProjection.projected G v p n f F r A (leaf variable a) X M E P).
 intros J g q ann b L K m fr win seen. pose proof (and_right _ _ _ (and_right _ _ _ seen)) as hb;rewrite ArithmeticReadbackParallelLeaves.leaf_rename in hb.
 eapply (use J g ann m);eapply transitivity;[eapply and_left;exact seen|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|]].
 exact (pinned J q _ _ b _ variable (rn g a) fr (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ hb)(eq_reflexivity _ _)).
Qed.
Definition copied G P p w n u x k variable a (mp:derives G (conditions P))(cost:derives G (room P w n u))(pm:derives G (frame p))
 (sx:sc G n x)(path:derives G (pre (p 0)(p 5)n x u k))(e:derives G (Eq x (leaf variable a))):derives G (nf P n u).
Proof. exact (scoped_leaf G P w n u x variable a mp cost sx e (pinned G p n x u k variable a pm path e)). Qed.
Theorem normal G P p q s w n r u F V k x f a A variable c (mp:derives G (conditions P))(cost:derives G (room P w n u))(pm:derives G (frame p))(sm:derives G (frame s))
 (nv:derives G (nf P n V))(sx:sc G n x)(form:derives G (Eq f(lam A(leaf variable c))))(h:derives G (cap p q s n r u F V k x f a)):derives G (nf P n u).
Proof.
 pose proof (ArithmeticParallelPassEffect.transport G p f (lam A (leaf variable c)) a a x form (eq_reflexivity _ _) (or_right _ _ _ (and_left _ _ _ (and_right _ _ _ h)))) as eff.
 pose (raw:=ArithmeticTypedSourceParallelContractum.from_effect G p A (leaf variable c) a x eff).
 pose (paths:=and_right _ _ _ (and_right _ _ _ h));pose (out:=and_left _ _ _ paths);pose (arg:=and_right _ _ _ (and_right _ _ _ paths)).
 destruct variable.
 - eapply ArithmeticRankedSubstitutionVariable.view;[exact (and_left _ _ _ pm)|exact raw| |].
   + intros J g name m ex;rewrite ArithmeticHereditaryNormalSyntax.normal_rename. lift m mp mq conditions_rename;lift m pm fp frame_rename;lift m cost rc ArithmeticGuardedCapturedNeutralNormal.room_ren;lift m out pp ArithmeticLambdaWorkerProfile.prefix_rename.
     exact (copied J (rename_parameters g P)(ren g p)(rn g w)(rn g n)(rn g u)(rn g x)(rn g k)true name mq rc fp (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx) pp ex).
   + intros J g m num ex;rewrite ArithmeticHereditaryNormalSyntax.normal_rename. lift m pm fp frame_rename;lift m sm fs frame_rename;lift m nv nn ArithmeticHereditaryNormalSyntax.normal_rename;
     lift m out pp ArithmeticLambdaWorkerProfile.prefix_rename;lift m arg pa ArithmeticLambdaWorkerProfile.prefix_rename.
     pose (eq:=ArithmeticCapturedArgumentEndpoint.paired J (ren g p)(ren g s)(rn g n)(rn g x)(rn g a)(rn g u)(rn g V)(rn g k) fp fs (symmetry _ _ _ ex) pp pa).
     pose (back:=symmetry _ _ _ eq);eapply ArithmeticFactTransport.transport;[|exact nn];eqs.
 - exact (copied G P p w n u x k false c mp cost pm sx out (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (and_left _ _ _ pm) raw)).
Qed.
End ArithmeticFusedHigherLeafNormal.
Print Assumptions ArithmeticFusedHigherLeafNormal.normal.
