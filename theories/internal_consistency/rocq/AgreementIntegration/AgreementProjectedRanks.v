(** Discriminate the two selected sort codes in the actual signed table,
    cancel their three successor offsets, and identify the original tagged
    rank codes. The recursive erasures and their equations stay in scope. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticModelCarrier ArithmeticOrderDeductions ArithmeticNaturalInjectivity.
From ManuscriptSortSeparation Require Endpoint.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From AgreementIntegration Require Import AgreementProductView AgreementSelectorTails AgreementApplicationResult AgreementSymbolicProjection
 AgreementChurchSelector AgreementProjectedRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition ranks G W R V H n a b i j (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (left:derives G(fact R(Succ W)Natural[a;plus3 i]))(right:derives G(fact R(Succ W)Natural[b;plus3 j]))
 (path:derives G(witness V H n(sort a)(sort b))):derives G(Eq i j).
Proof.
 eapply ex_elim;[exact path|].
 match goal with |-derives (?F::?J) _=>pose proof(and_right _ _ _ (here J F))as r;
 assert(mv:moves G(F::J) S)by(intros A P;apply under,renaming,P)end.
 pose proof(mv _ raw)as m;rewrite model_rename in m;pose proof(mv _ six)as h;rewrite model_ren in h.
 pose proof(mv _ left)as l;pose proof(mv _ right)as d;rewrite fact_rename in l,d.
 unfold shift_term in r;rewrite !sort_ren in r.
 pose(e:=Endpoint.decoded _ _ _ _ _ _ _ _ _ _ _ m h r l d).
 do 3(eapply imp_elim;[apply arithmetic,successor_injective|]);exact e.
Qed.
Definition same_code G O T a b i j (raw:derives G(model O T(Succ O)))
 (x:derives G(fact T(Succ O)Natural[a;i]))(y:derives G(fact T(Succ O)Natural[b;j]))(eq:derives G(Eq i j)):derives G(Eq a b).
Proof. eapply ArithmeticNaturalInjectivity.natural_injective;[exact raw| |exact y].
 eapply two_equal;[apply eq_reflexivity|exact eq|exact x]. Qed.
Theorem products G p n a b c d A B C D L U e Z (h:supply G p)
 (P:derives G(erases(p 0)(p 1)n(prod a b A B)L))(Q:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (E:derives G(signed(p 0)(p 1)n e L U))
 (use:forall J f,moves G J f->forall K g,moves J K g->forall v w,
 let t:=fun s=>rn g(rn f s) in
 product_view K(t(p 0))(t(p 3))(Succ(t(p 2)))(t(p 1))(t n)(t a)(t b)(t A)(t B)(t L)v->
 product_view K(t(p 0))(t(p 3))(Succ(t(p 2)))(t(p 1))(t n)(t c)(t d)(t C)(t D)(t U)w->
 derives K(Eq(v 5)(w 5))->derives K(Eq(v 6)(w 6))->
 derives K(Eq(t a)(t c))->derives K(Eq(t b)(t d))->
 derives K(witness(t(p 11))(t(p 12))(t n)(v 9)(w 9))->
 derives K(witness(t(p 11))(t(p 12))(t n)(lam dummy(v 10))(lam dummy(w 10)))->
 derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(open_fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h P Q E).
 intros J f mf K g mg v w t l r all.
 pose(p':=acted g(acted f p));pose(s:=move _ _ _ _ mg(move _ _ _ _ mf h)).
 pose(ow:=ArithmeticOrderDeductions.transitive _ _ _ _ (include_small _ _ s)(include_large _ _ s)).
 pose(promote:=ArithmeticModelCarrier.original_fact K (p' 2)(p' 6)(p' 3)(p' 7) Natural).
 pose(d1:=domain_high _ _ _ _ _ _ _ _ _ _ _ _ l);pose(d2:=domain_high _ _ _ _ _ _ _ _ _ _ _ _ r).
 pose(c1:=codomain_high _ _ _ _ _ _ _ _ _ _ _ _ l);pose(c2:=codomain_high _ _ _ _ _ _ _ _ _ _ _ _ r).
 pose(up:=fun xs=>promote xs ow(original _ _ s)(large _ _ s)).
 pose(read:=ranks K (p' 6)(p' 7)(p' 11)(p' 12)(t n)).
 pose(da:=read _ _ _ _ (large _ _ s)(final _ _ s)(up _ d1)(up _ d2)(all first_grade)).
 pose(db:=read _ _ _ _ (large _ _ s)(final _ _ s)(up _ c1)(up _ c2)(all second_grade)).
 apply(use J f mf K g mg v w l r da db).
 - exact(same_code _ _ _ _ _ _ _ (original _ _ s)(domain_rank _ _ _ _ _ _ _ _ _ _ _ _ l)(domain_rank _ _ _ _ _ _ _ _ _ _ _ _ r)da).
 - exact(same_code _ _ _ _ _ _ _ (original _ _ s)(codomain_rank _ _ _ _ _ _ _ _ _ _ _ _ l)(codomain_rank _ _ _ _ _ _ _ _ _ _ _ _ r)db).
 - exact(all domain).
 - exact(all codomain).
Qed.
Print Assumptions products.

Theorem grades G p n a b c d A B C D L U e (h:supply G p)
 (P:derives G(erases(p 0)(p 1)n(prod a b A B)L))(Q:derives G(erases(p 0)(p 1)n(prod c d C D)U))
 (E:derives G(signed(p 0)(p 1)n e L U)):derives G(And(Eq a c)(Eq b d)).
Proof.
 eapply(products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h P Q E).
 intros J f mf K g mg v w t l r di dj ei ej da db;apply and_intro;[exact ei|exact ej].
Qed.
Print Assumptions grades.
