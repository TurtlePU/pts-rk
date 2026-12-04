(** Binders in the shared scalar H translation. The two environments can
    differ in every register except the physical top, period and member table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From UniformTarget Require Cut.
From ModelData Require Lookup.
From TableHierarchy Require Check Language.
From OrdinalTable Require Board.
Import ListNotations FirstOrder FunctionalSyntax.
Module Q := TableHierarchy.Check.
Module HLang := TableHierarchy.Language.
Definition reg i := 20+i.
Definition slot {n} (v:nat->term n) i := v(reg i).
Definition read {n} (v:nat->term n) q := fm v (Q.expand q).
Definition agrees {n} (e v:nat->term n) := v 0=e 1 /\ v 1=e 2 /\ v 2=e 3.
Definition view {n} (e:nat->term n) i := if i <? 8 then e (S i) else e i.
Lemma view_ok {n} (e:nat->term n) : agrees e (view e).
Proof. repeat split;reflexivity. Qed.
Lemma set_ok {n} (e v:nat->term n) f x : agrees e v -> agrees e (set v (reg f) x).
Proof. exact (fun h=>h). Qed.
Lemma up_ok {n} (e v:nat->term n) f : agrees e v -> agrees (Board.raised e) (up v (reg f)).
Proof. intros [h [j k]];unfold agrees,up,set,Board.raised;cbn;repeat split;congruence. Qed.
Lemma raised_ok {n} (e v:nat->term n) : agrees e v -> agrees (Board.raised e) (Board.raised v).
Proof. intros [h [j k]];unfold agrees,Board.raised;congruence || (repeat split;congruence). Qed.
Lemma set_new {n} (v:nat->term n) f x : slot (set v (reg f) x) f=x.
Proof. unfold slot,set;now rewrite Nat.eqb_refl. Qed.
Lemma set_old {n} (v:nat->term n) f i x : i<f -> slot(set v (reg f) x)i=slot v i.
Proof. intro h;unfold slot,set;rewrite (proj2(Nat.eqb_neq (reg i) (reg f)) ltac:(unfold reg;lia));reflexivity. Qed.
Lemma up_new {n} (v:nat->term n) f : slot(up v (reg f))f=variable fzero.
Proof. apply set_new. Qed.
Lemma up_old {n} (v:nat->term n) f i : i<f -> slot(up v(reg f))i=trename fsucc(slot v i).
Proof. apply set_old. Qed.
Lemma read_ren {n} (v:nat->term n) q : frename fsucc(read v q)=read(Board.raised v)q.
Proof. apply Cut.template_ren;reflexivity. Qed.
Lemma member {n} (e v:nat->term n) i j : agrees e v ->
 read v(Q.mem i j)=Board.mem e (slot v i)(slot v j).
Proof.
 intros [_ [p m]]. change (Lookup.row (v 1)(v 2)(slot v i)(slot v j)=Board.mem e (slot v i)(slot v j)).
 unfold Board.mem;now rewrite p,m.
Qed.
Lemma equality {n} (v:nat->term n) i j : read v(Q.same i j)=equal(slot v i)(slot v j).
Proof. reflexivity. Qed.

Local Abbreviation v0 := (variable fzero).
Lemma all {n} G (v:nat->term n) f q (P:formula n) (keep:derives G P)
 (use:forall J,derives J(frename fsucc P)->derives J(less_equal v0(trename fsucc(v 0)))->
        derives J(read(up v(reg f))q)) : derives G(read v(Q.every f q)).
Proof.
 eapply implication_elim;[|exact keep]. apply implication_intro,universal_intro,implication_intro.
 change (derives (less_equal (slot(up v(reg f))f) (trename fsucc(v 0)) :: map(frename fsucc)(P::G))
                  (read(up v(reg f))q)).
 rewrite up_new. apply use;[apply under,here_rule|apply here_rule].
Qed.
Lemma witness {n} G (v:nat->term n) f q x (fit:derives G(less_equal x(v 0)))
 (body:derives G(read(set v(reg f)x)q)) : derives G(read v(Q.no(Q.every f(Q.no q)))).
Proof.
 apply implication_intro.
 pose proof(all_read _ v (reg f) (Arr (Le (V(reg f)) (V 0)) (Not(Q.expand q))) x (here_rule G _)) as test.
 cbn [fm tm Not] in test.
 assert (bx:derives (read v(Q.every f(Q.no q))::G) (less_equal ((set v(reg f)x)(reg f)) ((set v(reg f)x)0))).
 { unfold set at 1;rewrite Nat.eqb_refl;apply under;exact fit. }
 eapply implication_elim;[eapply implication_elim;[exact test|exact bx]|apply under;exact body].
Qed.
Lemma open_cell {n} G (e:nat->term n) i (P B:formula n) (keep:derives G P)
 (world:derives G(Board.table e))(fit:derives G(less_equal i (e 0)))
 (use:forall J, derives J(frename fsucc P)->derives J(Board.cell (Board.raised e)(trename fsucc i)v0)->
                derives J(frename fsucc B)) : derives G B.
Proof.
 eapply implication_elim;[|exact keep]. apply implication_intro.
 eapply existential_elim;[apply under;exact(Board.select _ _ _ world fit)|].
 apply use;[apply under,here_rule|apply here_rule].
Qed.
Lemma conjH {n} G (p q:formula n) : derives G p -> derives G q ->
 derives G(neg(implication p(neg q))).
Proof.
 intros a b;apply implication_intro;eapply implication_elim;[|apply under;exact b].
 eapply implication_elim;[apply here_rule|apply under;exact a].
Qed.
Lemma insert {n} G (new same old:formula n) :
 derives G(iff new(disjunction same old)) ->
 derives G(neg(implication (implication new(implication(neg same)old))
                      (neg(implication(implication(neg same)old)new)))).
Proof.
 intro law;apply conjH;apply implication_intro.
 - apply implication_intro;eapply disjunction_elim.
   + eapply implication_elim;[apply under,under;exact(conjunction_left _ _ _ _ law)|apply under,here_rule].
   + apply source_ex_falso;eapply implication_elim;[apply under,here_rule|apply here_rule].
   + apply here_rule.
 - eapply implication_elim;[apply under;exact(conjunction_right _ _ _ _ law)|].
   apply (Branch.cases _ same);[apply disjunction_left,here_rule|apply disjunction_right].
   eapply implication_elim;[apply under,here_rule|apply here_rule].
Qed.
