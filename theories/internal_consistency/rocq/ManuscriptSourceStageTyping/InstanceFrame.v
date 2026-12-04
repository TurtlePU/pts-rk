(** The common original service, fixed site tables and literal substitution
    premises survive all the witness eliminations of an application pair. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Sites Family Midpoint Occurrence StagePacket.
From ManuscriptSourceCoherence Require SubstituteState.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Record inputs := frame {
 original_width:term; original_table:term; tags:term;
 raw_width:term; raw_table:term; six_width:term; six_table:term
}.
Definition sites e := Midpoint.sites (original_width e) (tags e)
 (raw_width e) (raw_table e) (six_width e) (six_table e).
Definition move f e := frame (rn f(original_width e)) (rn f(original_table e)) (rn f(tags e))
 (rn f(raw_width e)) (rn f(raw_table e)) (rn f(six_width e)) (rn f(six_table e)).
Lemma entry f e i : act f(sites e)i = sites(move f e)i.
Proof. destruct i as [|[|[|[|[|[|i]]]]]];try reflexivity.
 destruct i;reflexivity.
Qed.
Lemma tables f e : Sites.tables(act f(sites e))=Sites.tables(sites(move f e)).
Proof. unfold Sites.tables;rewrite !entry;reflexivity. Qed.
Lemma site f e n t v a : Sites.site(act f(sites e))n t v a=Sites.site(sites(move f e))n t v a.
Proof. unfold Sites.site;rewrite !entry;reflexivity. Qed.
Lemma family f e V H z n x y :
 Family.family(act f(sites e))V H z n x y=Family.family(sites(move f e))V H z n x y.
Proof. unfold Family.family,Family.branch,Family.pair,Sites.site,Family.mapped;rewrite !entry;reflexivity. Qed.
Lemma packet f e z n x y :
 StagePacket.packet(RoundLogic.mapped(rn f)(sites e))z n x y=StagePacket.packet(sites(move f e))z n x y.
Proof. apply Occurrence.packet_ext,entry. Qed.
Definition raw e op xs := fact(original_table e)(Succ(original_width e))op xs.
Record context G e z n u s t x y := ready {
 original : derives G(model(original_width e)(original_table e)(Succ(original_width e)));
 fixed : derives G(Sites.tables(sites e));
 cover : derives G(Le(Midpoint.fee(original_width e))(raw_width e));
 within : derives G(Le(raw_width e)z);
 operand : derives G(raw e Scope[n;u]);
 left_cut : derives G(raw e Substitute[Zero;u;s;x]);
 right_cut : derives G(raw e Substitute[Zero;u;t;y])
}.
Lemma transport G J f e z n u s t x y (m:mv G J f) (C:context G e z n u s t x y) :
 context J (move f e) (rn f z) (rn f n) (rn f u) (rn f s) (rn f t) (rn f x) (rn f y).
Proof.
 destruct C as [O T F W U L R];constructor.
 - pose proof(m _ O)as D;rewrite model_rename in D;exact D.
 - pose proof(m _ T)as D;rewrite Sites.tables_ren,tables in D;exact D.
 - pose proof(m _ F)as D;cbn[rename_formula]in D;rewrite Midpoint.fee_ren in D;exact D.
 - exact(m _ W).
 - pose proof(m _ U)as D;unfold raw in D;rewrite fact_rename in D;exact D.
 - pose proof(m _ L)as D;unfold raw in D;rewrite fact_rename in D;exact D.
 - pose proof(m _ R)as D;unfold raw in D;rewrite fact_rename in D;exact D.
Qed.
