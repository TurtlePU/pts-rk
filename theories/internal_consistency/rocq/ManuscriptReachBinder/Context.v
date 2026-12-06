(** Recover the parent raw context from the actual body certificate. The
    receiver pays the two fields of that context even if the WF donor is larger. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedContextRecovery ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticSerializationBounds ArithmeticFusedZeroBinderPrice ArithmeticCallBounds ArithmeticBinaryConstructors.
From ManuscriptCompactRaw Require Bank.
From ManuscriptPassCompactLookup Require DonorLookup.
From ManuscriptOperandScope Require Telescope.
From ManuscriptErasureShift Require Resources.
From ManuscriptSignedShift Require ShiftFrame.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require TypedContext.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation ext:=TypingProgram.extend.
Lemma basis_price G n D b (dn:le G n b)(dt:le G D b):le G(DonorLookup.basis n D)(it 112 b).
Proof.
 pose(F:=fun i:nat=>match i with 0=>n|_=>D end).
 pose proof(ArithmeticTermTowerBounds.expression_bound(DonorLookup.basis(Var 0)(Var 1))G F b
 ltac:(intros [|i];assumption))as h.
 unfold DonorLookup.basis in h;rewrite ArithmeticFusedContextRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in h.
 exact h.
Qed.
Theorem recover G V H W R U P n D E
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(wf:derives G(VariablePremises.wf V H n D E))
 (room:le G(DonorLookup.basis n D)U):derives G(fact P(Succ U)Context[n;D]).
Proof.
 eapply(Bank.with_donor _ _ _ _ _ _ raw six);intros J f a m v h w r funds.
 pose proof(m _ wf)as ctx;rewrite VariablePremises.wf_ren,<-v,<-h in ctx.
 pose(tel:=Telescope.from_wf _ _ _ _ _ funds ctx).
 pose proof(m _ dst)as dest;rewrite model_rename in dest.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite DonorLookup.basis_ren in fee.
 rewrite fact_rename;eapply ArithmeticFusedContextRecovery.recover;
 [exact(ShiftFrame.scope_raw _ _ (Resources.base _ _ funds))|exact dest|exact fee|exact tel|apply reflexive].
Qed.
Definition parent_wf G V H W R n D E A j c s B g
 (model0:derives G(TypingProgram.model V R(Succ W)H))
 (body:derives G(typed V H(Succ n)(ext D A)(ext E j)c s B g)):derives G(VariablePremises.wf V H n D E):=
 VariablePremises.drop_wf _ _ _ _ _ _ _ _ A j model0(TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ model0 body).
Lemma serialized G z:le G(ArithmeticSerializationBounds.limit z)(it 256 z).
Proof.
 eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSerializationBounds.limit_subst eq_refl);apply reflexive|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Print Assumptions recover.
Print Assumptions basis_price.
