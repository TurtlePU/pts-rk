(** Allocate all receivers of Firing.children once, irrespective of how
    many conversions hid the head lambda or what their classifiers were. *)
From Stdlib Require Import List Lia.
From ManuscriptFiringDomain Require Operand Firing.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptUntaggedEquality Require OpeningModels.
From AgreementIntegration Require AgreementProjectedRows AgreementOpeningFrame.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation env:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Definition base (p:env):=Add(p 0)(p 11).
Definition target p:=Workspace.price(base p).
Lemma target_ren p f:rn f(target p)=target(acted f p).
Proof. unfold target,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition programs j:=match j with 0=>Supply.typing|_=>Supply.labels end.

Lemma tables G e p Z (M:derives G(Path.resources e))(pr:AgreementProjectedRows.supply G p)
 (raw:derives G(Le(e 2)(p 2)))(tv:derives G(Le(e 0)(p 0)))(lv:derives G(Le(e 4)(p 0)))
 (use:forall J f,moves G J f->forall H K,
 Operand.bank J(acted f e)(acted f p)(base(acted f p))(target(acted f p))H K->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.collect 2 G programs(fun _=>target p)(p 6)(p 7));intros J f m models rows.
 apply(use J f m(models 0)(models 1)). pose proof(m _ M)as mm;rewrite Path.resources_ren in mm.
 pose(q:=acted f p). pose(left:=ArithmeticAdditionCancellation.extend_right J(q 0)(q 11)).
 constructor;try exact(L _ _ _(L _ _ _ mm));try exact(R _ _ _(L _ _ _ mm));try exact(L _ _ _(R _ _ _ mm)).
 - exact(AgreementProjectedRows.move _ _ _ _ m pr).
 - exact(m _ raw).
 - exact(transitive _ _ _ _ (m _ tv)left).
 - exact(transitive _ _ _ _ (m _ lv)left).
 - exact left.
 - apply ArithmeticDigitBounds.extend_left.
 - apply reflexive.
 - pose proof(snd(rows 0 ltac:(lia)))as H;change(derives J(TypingProgram.model(rn f(target p))(rn f(p 7))(Succ(rn f(p 6)))(models 0)))in H.
   rewrite target_ren in H;exact H.
 - pose proof(snd(rows 1 ltac:(lia)))as K;change(derives J(CertificateLabels.model(rn f(target p))(models 1)))in K.
   rewrite target_ren in K;exact K.
Qed.
Definition z (e:env):=Add(e 15)(Add(e 4)(e 2)).
Lemma projections G e Z (M:derives G(Path.resources e))
 (use:forall J f,moves G J f->forall p q H K,
 Operand.bank J(acted f e)p(base p)(target p)H K->AgreementOpeningFrame.opening J p q->
 derives J(Le(rn f(e 15))(p 0))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(OpeningModels.for_comparison G(z e));intros J f p q mv tv rw pr op bounds.
 pose proof(mv _ M)as mm;rewrite Path.resources_ren in mm.
 pose(t:=acted f e).
 assert(six:derives J(Le(t 15)(p 0)))by(rewrite tv;apply ArithmeticAdditionCancellation.extend_right).
 assert(raw:derives J(Le(t 2)(p 2)))by(rewrite rw;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]).
 assert(lv:derives J(Le(t 4)(p 0)))by(rewrite tv;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 assert(old:derives J(Le(t 0)(p 0))).
 { eapply transitive;[eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact(R _ _ _(R _ _ _(R _ _ _ mm)))]|exact six]. }
 eapply(tables J t p _ mm pr raw old lv);intros I g m H K w.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(join:=Supply.join _ _ _ _ _ mv m).
 assert(w':Operand.bank I(acted(fun j=>g(f j))e)(acted g p)(base(acted g p))(target(acted g p))H K).
 { destruct w;constructor;unfold t,acted in *;try assumption;
   rewrite ?(rename_term_comp(e 0)g f),?(rename_term_comp(e 1)g f),?(rename_term_comp(e 2)g f),
    ?(rename_term_comp(e 3)g f),?(rename_term_comp(e 4)g f),?(rename_term_comp(e 5)g f) in *;assumption. }
 apply(use I _ join (acted g p)(acted g q)H K w' (AgreementOpeningFrame.move_opening _ _ _ _ _ m op)).
 change(derives I(Le(rn(fun i=>g(f i))(e 15))(rn g(p 0))));rewrite <-(rename_term_comp(e 15)g f);exact(m _ six).
Qed.

Definition spine (e:env) T i:=match i with 15=>Workspace.price(e 0)|16=>T|_=>e i end.
Lemma prepare G e Z (raw:derives G(model(e 2)(e 3)(Succ(e 2))))(M:derives G(Body.models e))
 (use:forall J f T,moves G J f->derives J(Path.resources(spine(acted f e)T))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.typing G(Workspace.price(e 0))(e 2)(e 3));intros J f m T cap tab.
 apply(use J f T m). pose proof(m _ M)as mm;rewrite Body.models_ren in mm.
 pose proof(m _ raw)as rr;rewrite model_rename in rr.
 change(derives J(TypingProgram.model(rn f(Workspace.price(e 0)))(rn f(e 3))(Succ(rn f(e 2)))T))in tab.
 unfold Workspace.price in tab;rewrite ArithmeticTermTowerBounds.iterate_rename in tab.
 exact(and_intro _ _ _ mm(and_intro _ _ _ rr(and_intro _ _ _ tab(reflexive _ _)))).
Qed.
Print Assumptions prepare.
Print Assumptions projections.
