(** Formation after deleting a declaration. Both output component erasures
    are computed from the old ax_pi fields and the actual full subject cut. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptErasureSubstitute Require FullNodes RawWrites.
From ManuscriptErasureLifting Require Donor.
From AgreementIntegration Require AgreementRebase.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
From ManuscriptDeletionWalk Require Abstraction Product FamilyCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition parent(p a w:env):=inputs p(coords ax_pi a)w.
Definition result(p a w:env):=answer p(coords ax_pi a)w.
Lemma result_ren p a w f:rename_formula f(result p a w)=result(act f p)(act f a)(act f w).
Proof. unfold result;rewrite answer_ren;unfold answer,Invariant.rows,mapped;
 repeat rewrite Abstraction.head_ren by(cbn;auto 9);reflexivity. Qed.
Record site G (p a w:env):Type:=Site {
 fixed_here:derives G(fixed p); input:derives G(parent p a w); numbers:derives G(Product.grades p a);
 locals:forall i,i<16->derives G(Le(w i)(p 25)) }.
Lemma move G J p a w f (m:moves G J f)(D:site G p a w):site J(act f p)(act f a)(act f w).
Proof.
 destruct D as [E P N fits];constructor.
 - pose proof(m _ E)as e;rewrite Abstraction.fixed_ren in e;exact e.
 - pose proof(m _ P)as h;unfold parent,inputs in h;cbn[rename_formula]in h;rewrite request_ren,credit_ren in h.
   unfold parent,inputs,request,sizes,credit,frame,cut,mapped in h|-*;repeat rewrite Abstraction.head_ren in h by(cbn;auto 9);exact h.
 - pose proof(m _ N)as h;unfold Product.grades,LookupBanks.rows in h;cbn[rename_formula]in h;rewrite !fact_rename in h;exact h.
 - intros;exact(m _ (fits _ H)).
Qed.
Lemma both G V H n X Y Z (rows:derives G(FamilyCut.pair V H n X Y))
 (use:forall J f,moves G J f->forall l r,derives J(erases(rn f V)(rn f H)(rn f n)(rn f X)l)->
 derives J(erases(rn f V)(rn f H)(Succ(rn f n))(rn f Y)r)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(FamilyCut.read G V H n X Z(and_left _ _ _ rows));intros J f m l dom.
 pose proof(m _ (and_right _ _ _ rows))as c;rewrite FamilyCut.has_ren in c.
 eapply(FamilyCut.read J _ _ _ _ _ c);intros I g h r cod;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(h _ dom)as d;rewrite erases_ren,!rename_term_comp in d.
 cbn[rn]in cod;rewrite !rename_term_comp in cod.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h)(rn g l)r d cod).
Qed.
Lemma room G n a b X Y B (small:derives G(Le(prod a b X Y)B))(depth:derives G(Le n B)):
 derives G(Le(FamilyCut.bill n X Y)(it 512 B)).
Proof.
 pose(y:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G TPi _ Y))small).
 pose(left:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G TPi _ Y))small).
 pose(x:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G TApp _ X))left).
 pose(v:=fun i=>match i with 0=>n|1=>X|_=>Y end).
 pose proof(ArithmeticTermTowerBounds.expression_bound(Add(Var 0)(lam(Var 1)(Var 2)))G v B
  ltac:(intros [|[|i]];first[exact depth|exact x|exact y]))as s.
 eapply transitive;[apply Donor.width_height|].
 change(derives G(Le(it 288(Add n(lam X Y)))(it(288+224)B)));rewrite ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.monotone;eapply transitive;[exact s|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition old_codes(p a w:env):=And(erases(p 14)(p 15)(Succ(w 1))(a 5)(a 11))(erases(p 14)(p 15)(Succ(Succ(w 1)))(a 6)(a 12)).
Lemma at_cut G p a w z B (D:site G p a w)(old:derives G(old_codes p a w))
 (op:derives G(erases(p 14)(p 15)(w 1)(w 5)z))
 (dn:derives G(Le(w 1)B))(ss:derives G(Le(w 11)B))(fee:derives G(Le(it 512 B)(p 12))):derives G(result p a w).
Proof.
 destruct D as [E P N bounds].
 pose(b:=raw_banks _ p E);pose(raw:=model_at b 10 ltac:(simpl;tauto));pose(six:=receiver _ p 0 _ eq_refl E).
 pose(req:=and_left _ _ _ P).
 assert(full:derives G(cut p w(w 5)(prod(a 3)(a 4)(a 5)(a 6))(w 11)))by(part req).
 assert(kn:derives G(Le(w 2)(w 1)))by(part req).
 eapply(FullNodes.product G(p 12)(p 13)(w 2)(w 5)(a 3)(a 4)(a 5)(a 6)(w 11)_ raw full).
 intros J f X Y u m root raised left right;rewrite result_ren.
 pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w).
 pose(D:=move _ _ _ _ _ _ m(Site G p a w E P N bounds)).
 pose(F:=fixed_here _ _ _ _ D);pose(R:=model_at(raw_banks _ pp F)10 ltac:(simpl;tauto));pose(M:=receiver _ pp 0 _ eq_refl F).
 pose proof(m _ old)as codes;unfold old_codes in codes;cbn[rename_formula]in codes;rewrite !erases_ren in codes.
 pose proof(m _ op)as active;rewrite erases_ren in active.
 pose(v:=fun i=>nth i[ww 1;ww 2;ww 5;rn f z;aa 5;aa 6;X;Y;u;aa 11;aa 12]Zero).
 assert(src:derives J(FamilyCut.source(pp 14)(pp 15)(pp 12)(pp 13)v)).
 { exact(and_intro _ _ _ (m _ kn)(and_intro _ _ _ active(and_intro _ _ _ (and_left _ _ _ codes)
  (and_intro _ _ _ (and_right _ _ _ codes)(and_intro _ _ _ raised(and_intro _ _ _ left right)))))). }
 pose proof(m _ fee)as paid;cbn[rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 pose(rawspace:=transitive _ _ _ _(room J _ _ _ X Y _ (left_equality _ _ _ _ root(m _ ss))(m _ dn))paid).
 pose(raw_six:=transitive _ _ _ _(receiver _ pp 7 _ eq_refl F)
  (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 J(pp 22))(receiver _ pp 4 _ eq_refl F))).
 pose(outputs:=FamilyCut.substitute J _ _ _ _ _ _ _ _ v R M src R M rawspace(transitive _ _ _ _ rawspace raw_six)).
 eapply(both J(pp 14)(pp 15)(ww 1)X Y _ outputs);intros I g h l r d c;rewrite result_ren.
 destruct(move _ _ _ _ _ _ h D)as [env0 parent0 grade0 fits].
 pose proof(h _ root)as shape0;cbn[rename_formula]in shape0;rewrite ManuscriptErasureSubstitute.ProductPayload.prod_ren in shape0.
 exact(Product.resident I _ _ _ _ _ l r env0 parent0 shape0 grade0 fits d c).
Qed.
Print Assumptions at_cut.
