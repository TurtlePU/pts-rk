(** Shift of the actual full wire selected at a source key. The two services
    are priced from the entering digit, independently of the weakening proof. *)
From SourceInduction Require Import OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticShiftEnvelopes
 ArithmeticShiftPolynomial ArithmeticPairSquaring ArithmeticCallArguments ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews.
From ManuscriptArithmeticElaboration Require PassScopeInduction PassScopePacket PassScopeStep PassScopes Allocation.
From ManuscriptArithmeticDecoration Require TagPackets TagInductionRules Storage SubjectTags.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptFullTagActions Require Product.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition width q:=ArithmeticScopeCarrier.scope_limit(Storage.ceiling q).
Definition bill q:=ArithmeticShiftEnvelopes.limit(width q).
Definition levels:=ArithmeticTermTowerBounds.height(bill(Var 0)).
Eval vm_compute in levels.
Lemma paid G q z (ticket:le G(it Schedule.levels q)z):le G(bill q)z.
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (bill(Var 0)) G(fun _=>q)q(fun _=>reflexive G q))|].
 eapply transitive;[|exact ticket];apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Lemma width_ren q f:rn f(width q)=width(rn f q).
Proof. unfold width;rewrite ArithmeticScopeCarrier.scope_limit_rename,TagPackets.ceiling_ren;reflexivity. Qed.
Lemma bill_ren q f:rn f(bill q)=bill(rn f q).
Proof. unfold bill;rewrite ArithmeticShiftEnvelopes.limit_rename,width_ren;reflexivity. Qed.
Theorem scopes G q R K V S c d D X T n full marks
 (src:derives G(model q R(Succ q)))(tags:derives G(SubjectTags.model(Storage.ceiling q)K))(dst:derives G(model V S(Succ V)))
 (room:le G(width q)V)(tree:derives G(row q R Tree[c;tj d D X T]))(num:derives G(row q R Natural[d;n]))
 (selected:derives G(TagPackets.ready_formula q K c full marks)):derives G(PassScopes.pair V S n full marks).
Proof.
 pose(res:=and_intro _ _ _ tags(and_intro _ _ _ dst room)).
 eapply(PassScopePacket.open_fields _ _ _ _ _ _ _ _ (PassScopeInduction.from_tree _ _ _ _ _ _ _ _ _ _ _ _ src res tree num));
 intros J f m x l got. pose proof(m _ selected)as old;rewrite TagPackets.formula_ren in old.
 pose proof(m _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose(eq:=TaggerFunction.unique _ _ _ _ _ _ _ _ tg(and_left _ _ _(and_left _ _ _ got))(and_left _ _ _ old)).
 unfold PassScopes.pair,PassScopes.scoped;cbn [rename_formula];rewrite !fact_rename;cbn [map].
 apply and_intro;[exact(ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_left _ _ _ eq)
  (and_left _ _ _(and_right _ _ _ got)))|exact(ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(and_right _ _ _ eq)
  (and_right _ _ _(and_right _ _ _ got)))].
Qed.
Theorem choose G q R K W S c d D X T n full marks Z
 (src:derives G(model q R(Succ q)))(tags:derives G(SubjectTags.model(Storage.ceiling q)K))(dst:derives G(model W S(Succ W)))
 (room:le G(bill q)W)(tree:derives G(row q R Tree[c;tj d D X T]))(num:derives G(row q R Natural[d;n]))
 (selected:derives G(TagPackets.ready_formula q K c full marks))
 (use:forall J f,mv G J f->forall y,le J y(ArithmeticPairSquaring.square(rn f full))->
  derives J(row(rn f W)(rn f S)Shift[Zero;rn f full;y])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(OriginalPackets.at_model G(width q));intros J f P mf _ model0;rewrite width_ren in model0.
 pose proof(mf _ src)as old;rewrite model_rename in old;pose proof(mf _ dst)as dest;rewrite model_rename in dest.
 pose proof(mf _ tree)as tr;pose proof(mf _ num)as dn;rewrite fact_rename in tr,dn;cbn [map]in tr,dn;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
 pose proof(mf _ tags)as tg;rewrite TagInductionRules.model_ren in tg;pose proof(mf _ selected)as actual;rewrite TagPackets.formula_ren in actual.
 pose(fit:=scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ old tg model0(reflexive _ _)tr dn actual).
 pose proof(mf _ room)as fee;cbn [rename_formula]in fee;rewrite bill_ren in fee.
 eapply(Product.raised _ _ _ _ _ _ _ _ model0 dest fee(and_left _ _ _ fit));intros I u mu y _ sh.
 pose proof(mu _ dest)as dm;rewrite model_rename in dm.
 pose proof(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ dm sh) as sz.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Allocation.compose _ _ _ _ _ mf mu)y).
 - unfold ArithmeticPairSquaring.square in sz|-*;rewrite !ArithmeticEquality.rename_term_comp in sz;exact sz.
 - rewrite !ArithmeticEquality.rename_term_comp in sh;exact sh.
Qed.
Print Assumptions paid.
Print Assumptions scopes.
Print Assumptions choose.
