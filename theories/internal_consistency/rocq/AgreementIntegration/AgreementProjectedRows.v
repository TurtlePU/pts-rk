(** Four signed projections from the actual product erasures and any signed
    equality between them. The continuation sees the concrete component
    Code, Natural, Shift and Tree rows in one scope. Only models and
    fixed elementary numerical room are supplied. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticRawSubstitutionModelSyntax ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From AgreementIntegration Require Import AgreementApplicationResult AgreementApplicationBudget AgreementSelectorPath AgreementChurchSelector AgreementSelectorScope
 AgreementProductView AgreementSymbolicProjection AgreementProductSelectors AgreementErasedScope AgreementSelectorTails.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sel:=AgreementChurchSelector.selector.
Local Abbreviation service:=ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation shape p:=(product_view _ (p 0)(p 3)(Succ(p 2))(p 1)).
(** 0,1 are the source six width and table; 2,3 its original checker.
    4,5 and 6,7 are the two original work tables. Slot 8 is the six
    table over the larger original at source width. 9,10 and 11,12 are
    the two paid six receivers. *)
Record supply G (p:nat->term):Type:={
 source:derives G(TypingProgram.model(p 0)(p 3)(Succ(p 2))(p 1));
 original:derives G(model(p 2)(p 3)(Succ(p 2)));
 small:derives G(model(p 4)(p 5)(Succ(p 4)));
 large:derives G(model(p 6)(p 7)(Succ(p 6)));
 lifted:derives G(TypingProgram.model(p 0)(p 7)(Succ(p 6))(p 8));
 compared:derives G(TypingProgram.model(p 9)(p 7)(Succ(p 6))(p 10));
 final:derives G(TypingProgram.model(p 11)(p 7)(Succ(p 6))(p 12));
 include_small:derives G(Le(p 2)(p 4));include_large:derives G(Le(p 4)(p 6));
 allocate:derives G(Le(Workspace.price(Add(p 0)(p 2)))(p 4));digits:derives G(Le(scope_width 5)(p 4));
 substitution:derives G(Le(service(p 4))(p 6));evaluation:derives G(Le(tier 11(p 6))(p 9));
 included:derives G(Le(p 0)(p 9));
 original_room:forall f,derives G(Le(Workspace.price(Add(p 0)(sel f)))(p 6));
 application_room:forall f,derives G(Le(receiver(capacity(Workspace.price(Add(p 0)(sel f)))(p 0)))(p 9));
 join_room:derives G(Le(tier 3(p 9))(p 11))
}.
Lemma width_ren k f:rn f(scope_width k)=scope_width k. Proof. apply ArithmeticCallSyntax.numeral_rename. Qed.
Local Opaque scope_width.
Lemma price_ren t f:rn f(Workspace.price t)=Workspace.price(rn f t).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma receiver_ren t f:rn f(receiver t)=receiver(rn f t).
Proof. unfold receiver;rewrite !price_ren;reflexivity. Qed.
Lemma side_ren f g:rn g(sel f)=sel f.
Proof. apply sel_ren. Qed.
Definition move G J g p (mv:moves G J g)(h:supply G p):supply J(acted g p).
Proof.
 destruct h as [s o b w l c q ob bw a d r v uv ro app end0];constructor;unfold acted.
 - pose proof(mv _ s)as m;rewrite model_ren in m;exact m.
 - pose proof(mv _ o)as m;rewrite model_rename in m;exact m.
 - pose proof(mv _ b)as m;rewrite model_rename in m;exact m.
 - pose proof(mv _ w)as m;rewrite model_rename in m;exact m.
 - pose proof(mv _ l)as m;rewrite model_ren in m;exact m.
 - pose proof(mv _ c)as m;rewrite model_ren in m;exact m.
 - pose proof(mv _ q)as m;rewrite model_ren in m;exact m.
 - exact(mv _ ob).
 - exact(mv _ bw).
 - pose proof(mv _ a)as m;cbn [rename_formula] in m;rewrite price_ren in m;exact m.
 - pose proof(mv _ d)as m;cbn [rename_formula] in m;rewrite width_ren in m;exact m.
 - pose proof(mv _ r)as m;cbn [rename_formula] in m;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in m;exact m.
 - pose proof(mv _ v)as m;cbn [rename_formula] in m;rewrite tier_ren in m;exact m.
 - exact(mv _ uv).
 - intro f;pose proof(mv _ (ro f))as m;cbn [rename_formula] in m;rewrite price_ren in m;cbn [rename_term] in m;rewrite side_ren in m;exact m.
 - intro f;pose proof(mv _ (app f))as m;cbn [rename_formula] in m;rewrite receiver_ren,cap_ren,price_ren in m;cbn [rename_term] in m;rewrite side_ren in m;exact m.
 - pose proof(mv _ end0)as m;cbn [rename_formula] in m;rewrite tier_ren in m;exact m.
Qed.
Definition evaluate G p n a b A B L v f (h:supply G p)(view:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v):
 paid G(p 9)(p 10)(p 6)11 Tree n(ap(church v)(sel f))(selected_value v f).
Proof.
 pose(paid:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ (ArithmeticAdditionCancellation.extend_right G (p 0)(p 2))) (allocate _ _ h)).
 pose(sc:=AgreementErasedScope.scope G (p 0)(p 1)(p 2)(p 3)(p 4)(p 5) (source _ _ h)(original _ _ h)(small _ _ h)(include_small _ _ h) paid(digits _ _ h)).
 exact(evaluated G (p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)(p 7)(p 9)(p 10)n a b A B L v f view
  (original _ _ h)(small _ _ h)(large _ _ h)(compared _ _ h)(include_small _ _ h)(include_large _ _ h)
  (allocate _ _ h)(digits _ _ h)(substitution _ _ h)(evaluation _ _ h)
  (sc _ _ _ (domain_row _ _ _ _ _ _ _ _ _ _ _ _ view))(sc _ _ _ (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ view))).
Qed.
Definition projected G p n a b c d A B C D L U e v w (h:supply G p)
 (P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(Q:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 (tree:derives G(signed(p 0)(p 1)n e(church v)(church w))) f:
 derives G(witness(p 11)(p 12)n(selected_value v f)(selected_value w f)).
Proof.
 pose(W:=transitive _ _ _ _ (include_small _ _ h)(include_large _ _ h)).
 pose(inc:=ArithmeticRelativeModelCarrier.included_models G TypingProgram.program (p 0)(p 0)(p 3)(Succ(p 2))(p 7)(Succ(p 6))(p 1)(p 8)
 (reflexive _ _)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ W)
 (ArithmeticModelCarrier.original_included _ _ _ _ _ W (original _ _ h)(large _ _ h))(source _ _ h)(lifted _ _ h)).
 assert(mid:derives G(row(p 0)(p 8)n e(church v)(church w))).
 { apply and_intro;[exact(and_left _ _ _ tree)|eapply ArithmeticPositiveMonotonicity.use_included;[exact inc|exact(and_left _ _ _ tree)|exact(and_right _ _ _ tree)]]. }
 eapply(selected G (p 0)(p 8)(p 7)(p 6)(p 9)(p 10)(p 11)(p 12)(sel f)n e(church v)(church w) _ _ 11 11 (lifted _ _ h)(compared _ _ h)(final _ _ h)(large _ _ h)(included _ _ h)
 (original_room _ _ h f)(application_room _ _ h f)(join_room _ _ h) mid).
 - eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (include_large _ _ h)(small _ _ h)(large _ _ h)).
   eapply(AgreementSelectorScope.side_scope G (p 4)(p 5)(Add(p 0)(p 2))n Zero Zero Zero f (small _ _ h));[|exact(allocate _ _ h)|exact(digits _ _ h)].
   intros [|[|[|[|[|i]]]]];try apply zero.
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 (domain_row _ _ _ _ _ _ _ _ _ _ _ _ P))|apply ArithmeticAdditionCancellation.extend_right].
 - exact(evaluate _ _ _ _ _ _ _ _ _ _ h P).
 - exact(evaluate _ _ _ _ _ _ _ _ _ _ h Q).
Qed.
Theorem open_fields G p n a b c d A B C D L U e Z (h:supply G p)
 (P:derives G(erases(p 0)(p 1)n(prod a b A B)L))(Q:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (E:derives G(signed(p 0)(p 1)n e L U))
 (use:forall J f,moves G J f->forall K g,moves J K g->forall v w,
 let t:=fun s=>rn g(rn f s) in
 product_view K(t(p 0))(t(p 3))(Succ(t(p 2)))(t(p 1))(t n)(t a)(t b)(t A)(t B)(t L)v->
 product_view K(t(p 0))(t(p 3))(Succ(t(p 2)))(t(p 1))(t n)(t c)(t d)(t C)(t D)(t U)w->
 (forall i,derives K(witness(t(p 11))(t(p 12))(t n)(selected_value v i)(selected_value w i)))->
 derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(open_signed_products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (source _ _ h)P Q E).
 intros J f mv K g mg v w t l r mid;apply(use J f mv K g mg v w l r).
 intro i;exact(projected K (acted g(acted f p)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ mg(move _ _ _ _ mv h)) l r mid i).
Qed.
Print Assumptions open_fields.
