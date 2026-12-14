(** Compute the unrecorded child classifier in the signed cut donor.
    Its very occurrence there pays for its copy in the shared raw bank
    and for the payload cell of the structural trace. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCrossModel ArithmeticCallBounds ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier ArithmeticExistingRawSubstitution ArithmeticSubstitutionModelRecovery
 ArithmeticAdditionOrder ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticFormulaActions ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPaidConversion Require OperandScope.
From ManuscriptErasureLifting Require Donor Rebase.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptSignedSubstitution Require Operand Frame Window.
From ManuscriptProbeDepth Require DomainScope.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Walk ApplicationScope.
From ManuscriptDeletionConversion Require Import Case Assemble.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation sf:=ManuscriptSignedSubstitution.Frame.setup.
Local Abbreviation get:=ManuscriptSignedSubstitution.Frame.get.
Local Abbreviation domain:=ManuscriptSignedSubstitution.Frame.domain.
Local Abbreviation limit:=ArithmeticSubstitutionModelRecovery.syntax_limit.
Lemma syntax_price G b:derives G(Le(limit b)(Workspace.price b)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound(limit(Var 0))G(fun _=>b)b(fun _=>reflexive _ _)) as h.
 rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. Qed.
Lemma scope_price G b n z (N:derives G(Le n b))(Z:derives G(Le z b)):
 derives G(Le(OperandScope.price(Add n z))(Workspace.price b)).
Proof.
 pose(a:=fun i=>match i with 0=>n|_=>z end).
 pose proof(ArithmeticTermTowerBounds.expression_bound(OperandScope.price(Add(Var 0)(Var 1)))G a b
  ltac:(intros [|i];first[exact N|exact Z]))as h.
 unfold OperandScope.price in h;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma width_mono G n t b (small:derives G(Le t b)):derives G(Le(Donor.width(Add n t))(Donor.width(Add n b))).
Proof. apply ArithmeticTermTowerBounds.monotone,ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.monotone,
 ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.right_monotone,small. Qed.

Definition charged G p w z:Type:=(derives G(sf(machine p)) * derives G(erases(p 14)(p 15)(w 1)(w 5)z) *
 derives G(Le(w 5)(domain(machine p))) * derives G(Le z(ManuscriptSignedSubstitution.Frame.credit(machine p)(w 1))) *
 derives G(Le(Donor.width(Add(w 1)(p 28)))(p 12)))%type.
Lemma machine_ren p f i:rn f(machine p i)=machine(act f p)i.
Proof. unfold machine;do 17(destruct i as [|i];[reflexivity|]);destruct i;reflexivity. Qed.
Lemma charged_move G J p w z f(m:moves G J f)(D:charged G p w z):charged J(act f p)(act f w)(rn f z).
Proof.
 destruct D as [[[[F op] u] Z] L];repeat split.
 - pose proof(m _ F)as h;rewrite ManuscriptSignedSubstitution.Frame.setup_ren in h.
   unfold sf,ManuscriptSignedSubstitution.Frame.setup,ManuscriptSignedSubstitution.Frame.resources,
    ManuscriptSignedSubstitution.Frame.collect in h|-*;exact h.
 - pose proof(m _ op)as h;rewrite erases_ren in h;exact h.
 - pose proof(m _ u)as h;cbn[rename_formula]in h;unfold domain,ManuscriptSignedSubstitution.Frame.credit,
   ManuscriptPassCertificateCost.Double.ceiling in h|-*;cbn[rn]in h;exact h.
 - exact(m _ Z).
 - pose proof(m _ L)as h;cbn[rename_formula]in h;rewrite Donor.width_ren in h;exact h.
Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem compute G p a w z Z (D:packet G p a w)(paid:charged G p w z)
 (use:forall J f,moves G J f->forall C,entry J(act f p)(act f a)(act f w)C(rn f z)->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct D as [[[env par] rows] fit]. destruct paid as [[[[F op] u] zi] L].
 pose(e:=machine p). pose(b:=raw_banks _ p env).
 pose(req:=and_left _ _ _ par).
 assert(N:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 assert(kn:derives G(Le(w 2)(w 1)))by(part req).
 assert(operand0:derives G(operand p w))by(part req).
 pose(physical:=rows 0 _ _ eq_refl).
 pose(sz:=fun i=>Workspace.field _ _ _ _ _ i physical).
 pose(don:=Operand.donor G e F). pose(bank:=get G e Frame.scope_bank F).
 pose(room:=transitive _ _ _ _ (syntax_price G(domain e))bank).
 pose(fits:=fun v (h:derives G(Le v(p 0)))=>Operand.bound_depth G e v(successor_right _ _ _ h)).
 pose(n0:=fits _ (sz 0)). pose(n1:=left_equality _ _ _ _ N n0).
 pose(n:=transitive _ _ _ _ (successor_right G (w 1)(w 1)(reflexive _ _))n1).
 pose(M:=get G e Frame.six0 F). pose(dst:=receiver G p 0 _ eq_refl env).
 pose(A:=ApplicationScope.recover G true(p 0)(p 1)(p 3)(p 2)(p 26)(p 27)(domain e)(a 0)(a 1)(a 2)(a 5)(a 7)(a 3)(a 8)
  (model_at b 0 ltac:(simpl;auto))M physical don room n0(fits _ (sz 5))).
 pose(op_sc:=ApplicationScope.recover G false(p 14)(p 15)(p 12)(p 13)(p 26)(p 27)(domain e)(w 1)(w 3)(w 4)(w 9)(w 5)(w 7)(w 8)
  (model_at b 10 ltac:(simpl;tauto))dst(and_left _ _ _ operand0)don room n u).
 pose(cl:=two_equal _ _ _ _ _ _ _ _ N(eq_reflexivity _ _)A).
 pose(cand:=ArithmeticExistingRawSubstitution.construct G(p 26)(p 27)(p 28)(p 29)(w 1)(w 2)(w 5)(a 3)
  don(get G e Frame.cuts F)(get G e Frame.totality F)op_sc cl kn).
 pose(source_bank:=get G e Frame.old F).
 pose(small_code:=transitive _ _ _ _ (Window.scope_budget G(p 0)(p 0)(reflexive _ _))
    (and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ source_bank))))).
 pose(rhs:=DomainScope.scope G(p 0)(p 1)(p 3)(p 2)(p 26)(p 27) M(model_at b 0 ltac:(simpl;auto))don
  (and_left _ _ _(and_right _ _ _(and_right _ _ _ source_bank)))small_code(a 0)(a 4)(a 10)(rows 2 _ _ eq_refl)).
 pose(rsc:=two_equal _ _ _ _ _ _ _ _ N(eq_reflexivity _ _)rhs).
 pose(right:=ArithmeticExistingRawSubstitution.construct G(p 26)(p 27)(p 28)(p 29)(w 1)(w 2)(w 5)(a 4)
  don(get G e Frame.cuts F)(get G e Frame.totality F)op_sc rsc kn).
 assert(visible:derives G(Le(w 13)(p 28))).
 { assert(supplied:derives G(cut p w(w 5)(a 4)(w 13)))by(part req).
   eapply ex_elim;[exact right|].
   match goal with |-derives (?B::?I) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G B);
    pose(cut0:=and_right _ _ _(here I B));pose(bound:=and_left _ _ _(here I B)) end.
   pose proof(m _ (get G e Frame.cuts F))as src;unfold Frame.item,Scopes.raw in src;rewrite model_rename in src.
   pose proof(m _ (model_at b 10 ltac:(simpl;tauto)))as dst0;unfold old in dst0;rewrite model_rename in dst0.
   pose proof(m _ supplied)as given;unfold cut,LookupBanks.rows in given;rewrite fact_rename in given.
   exact(left_equality _ _ _ _ (ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ src dst0 cut0 given)bound). }
 pose(R:=transitive _ _ _ _ (width_mono G(w 1)(w 13)(p 28)visible)L).
 eapply ex_elim;[exact cand|].
 match goal with |-derives (?B::?I) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G B);
    pose(cut0:=and_right _ _ _(here I B));pose(bound:=and_left _ _ _(here I B)) end.
 pose(pp:=act S p);pose(ww:=act S w);pose(ee:=machine pp).
 destruct(charged_move G _ p w z S m (F,op,u,zi,L))as [[[[F1 op1] u1] zi1] L1].
 pose proof(m _ R)as R1;cbn[rename_formula]in R1;rewrite Donor.width_ren in R1.
 pose(copied:=Operand.into_raw _ ee Substitute _ F1 cut0).
 pose(small:=transitive _ _ _ _ bound(transitive _ _ _ _
   (ArithmeticTermTowerBounds.increasing 256 _ (pp 28))(get _ ee Frame.leaf_room F1))).
 assert(zb:derives G(Le z(domain e))).
 { eapply transitive;[exact zi|];apply ManuscriptPassCertificateCost.Double.mono,ArithmeticAdditionOrder.right_monotone.
   exact(successor_right _ _ _(ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ N(sz 0)))). }
 pose(fee:=transitive _ _ _ _ (scope_price G(domain e)(w 1)z n zb)bank).
 pose proof(m _ fee)as fee';cbn[rename_formula]in fee';rewrite OperandScope.price_ren in fee'.
 apply(use _ S m (Var 0)).
 exact(F1,copied,small,op1,fee',zi1,transitive _ _ _ _ (width_mono _ (ww 1)_ _ bound)L1,R1).
Qed.
Definition supply S:=forall G p a w Z,derives G(subst_formula p S)->packet G p a w->
 (forall J f,moves G J f->forall z,charged J(act f p)(act f w)z->derives J(rename_formula f Z))->derives G Z.
Theorem deduct S (available:supply S):Rules.branch(Walk.setup S)conversion.
Proof.
 intros G p a w svc six head bounds old raw IH fit req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p S)))in svc.
 pose proof(and_left _ _ _ svc)as env;rewrite fixed_sub in env.
 assert(D:packet G p a w)by exact(env,req,old,fit). change(derives G(output p a w)).
 eapply(available G p a w _ (and_right _ _ _ svc)D);intros J f m z charges;rewrite out_ren.
 pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w).
 pose(D':=move _ _ _ _ _ _ m D).
 pose(child:=ih_ren G J p a f m(IH 0 _ eq_refl)).
 eapply(compute J pp aa ww z _ D' charges);intros K g mg C H;rewrite out_ren.
 exact(at_site _ _ _ _ _ _ (move _ _ _ _ _ _ mg D')H(ih_ren _ _ _ _ _ mg child)).
Qed.
Print Assumptions deduct.
