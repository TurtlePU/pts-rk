(** Bounded induction on the incoming Tree key in the original joint model. *)
From ManuscriptSourceSix Require Import BinderSigned.
From AgreementIntegration Require Import AgreementSignedInduction AgreementApplicationResult.
From AgreementIntegration Require AgreementApplication.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptPricedLift Require Import Packet.
From ManuscriptPricedLift Require Constructors Profile.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassObservation ArithmeticFusedSymbolicVectorEquality
 ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Lemma sym G k p n e s t (M:derives G(Packet.bank p))(A:derives G(guard k p n))(old:derives G(row(p 0)(p 1)n e s t))
 (ih:derives G(output k p n e s t)):derives G(output k p n(unary ESym e)t s).
Proof.
 eapply Packet.opening;[exact ih|];intros J f w mv F C P.
 rewrite Packet.output_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof(mv _ M)as m;rewrite Packet.bank_ren in m;pose proof(mv _ A)as a;rewrite guard_ren in a.
 pose proof(mv _ old)as o;rewrite row_ren in o.
 exact(Constructors.sym _ _ _ _ _ _ _ _ m a o F C P).
Qed.
Lemma level_ren k p n f:rn f(level k p n)=level k(act f p)(rn f n).
Proof. destruct k;reflexivity. Qed.
Lemma trans G k p n e d s m t (M:derives G(Packet.bank p))(A:derives G(guard k p n))
 (l:derives G(row(p 0)(p 1)n e s m))(r:derives G(row(p 0)(p 1)n d m t))
 (il:derives G(output k p n e s m))(ir:derives G(output k p n d m t)):
 derives G(output k p n(binary ETrans e d)s t).
Proof.
 eapply Packet.opening;[exact il|];intros J f w mv F C P.
 pose proof(mv _ ir)as ir';rewrite Packet.output_ren in ir'.
 rewrite Packet.output_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ M)as m1;rewrite Packet.bank_ren in m1;pose proof(mv _ A)as a1;rewrite guard_ren in a1.
 pose proof(mv _ l)as l1;pose proof(mv _ r)as r1;rewrite row_ren in l1,r1.
 eapply Packet.opening;[exact ir'|];intros K g v mg U D R.
 rewrite Packet.output_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(mg _ m1)as m2;rewrite Packet.bank_ren in m2;pose proof(mg _ a1)as a2;rewrite guard_ren in a2.
 pose proof(mg _ l1)as l2;pose proof(mg _ r1)as r2;rewrite row_ren in l2,r2.
 pose proof(mg _ F)as fw;rewrite fund_ren,AgreementApplication.base_ren in fw.
 pose proof(mg _ C)as cw;rewrite Profile.cost_ren in cw.
 pose proof(mg _ P)as pw;rewrite row_ren,!plug_ren,level_ren in pw.
 exact(Constructors.trans _ _ _ _ _ _ _ _ _ _ _ m2 a2 l2 r2 fw U cw D pw R).
Qed.
Theorem handlers shape:handles(Packet.invariant shape)(Packet.bank Var).
Proof.
 intros G p a x k valid B F children raw ih;rewrite Packet.bank_sub in B.
 pose(y:=AgreementSignedInduction.regs(fields k a)).
 eapply(ArithmeticFusedSymbolicVectorEquality.transport G 4 (Packet.invariant shape) p y x).
 { intros [|[|[|[|i]]]] h;try lia;first[exact(F 1)|exact(F 0)|exact(F 2)|exact(F 3)]. }
 rewrite Packet.value;unfold Packet.point;apply imp_intro,imp_intro.
 match goal with |-derives ?J _=>assert(mv:forall A,derives G A->derives J A)by(intros A H;do 2 apply under;exact H)end.
 pose(M:=mv _ B);pose(O:=fun i o ys H=>mv _ (raw i o ys H));pose(C:=fun i o ys H=>mv _ (children i o ys H)).
 destruct k;try solve[exfalso;cbn in valid;intuition discriminate];cbn[y AgreementSignedInduction.regs fields nth]in *.
 - eapply Constructors.refl;[exact M|apply here|apply under,here|exact(O 0 _ _ eq_refl)].
 - eapply Constructors.reduction;[exact M|apply here|exact(C 0 _ _ eq_refl)].
 - pose proof(mv _ (ih 0 _ eq_refl))as H;rewrite Packet.value in H;pose(c:=C 0 _ _ eq_refl).
   eapply sym;[exact M|apply here|exact c|exact(imp_elim _ _ _ (imp_elim _ _ _ H c)(here _ _))].
 - pose proof(mv _ (ih 0 _ eq_refl))as L;pose proof(mv _ (ih 1 _ eq_refl))as H;rewrite Packet.value in L,H.
   pose(l:=C 0 _ _ eq_refl);pose(r:=C 1 _ _ eq_refl).
   eapply trans;[exact M|apply here|exact l|exact r|exact(imp_elim _ _ _ (imp_elim _ _ _ L l)(here _ _))|
   exact(imp_elim _ _ _ (imp_elim _ _ _ H r)(here _ _))].
Qed.
Print Assumptions handlers.
