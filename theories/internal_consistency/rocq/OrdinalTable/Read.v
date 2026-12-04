(** External induction on the literal Hw numeral. The score, carrier, table
    payloads and object denotations remain arbitrary object-R terms. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require StandardCapacity.
From TableHierarchy Require Check Language.
From OrdinalTable Require Board Binders.
Import ListNotations FirstOrder FunctionalSyntax Binders.
Module H := Hw.Syntax.
Module T := Hw.Theories.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation num := FunctionalSyntax.numeral.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Definition state {n} (e:nat->term n) i x :=
 conjunction (Board.table e) (conjunction (less_equal (num i) (e 0)) (Board.cell e (num i) x)).
Lemma moved {n} (e:nat->term n) i x :
 frename fsucc (state e i x)=state (Board.raised e) i (lift x).
Proof. unfold state;cbn [frename];rewrite Board.table_ren,Board.cell_ren,rename_numeral;reflexivity. Qed.

Definition insertion f x y :=
 let eq := Q.same f x in let old := Q.mem f x in let new := Q.mem f y in
 let either := Q.arr (Q.no eq) old in
 HLang.conjH (Q.arr new either) (Q.arr either new).
Lemma successor_column {n} G (e v:nat->term n) f i x y (old:x<f)(new:y<f)
 (align:agrees e v)(sy:derives G(state e (S i) (slot v y)))
 (cx:derives G(Board.cell e (num i) (slot v x))) :
 derives G(read v(Q.every f(insertion f x y))).
Proof.
 apply (all _ _ _ _ _ (conjunction_intro _ _ _ _ sy cx)).
 intros J kept in_dom.
 change (derives J(conjunction (frename fsucc(state e (S i)(slot v y)))
                               (frename fsucc(Board.cell e (num i)(slot v x))))) in kept.
 rewrite moved,Board.cell_ren,rename_numeral in kept.
 set (w:=up v(reg f)). set (E:=Board.raised e).
 pose (al:=up_ok _ _ f align).
 change (derives J(neg(implication
  (implication (read w(Q.mem f y)) (implication (neg(read w(Q.same f x))) (read w(Q.mem f x))))
  (neg(implication (implication (neg(read w(Q.same f x))) (read w(Q.mem f x))) (read w(Q.mem f y))))))).
 apply insert. rewrite (member E w f y al),(member E w f x al),equality.
 unfold w;rewrite up_new,!up_old by assumption.
 pose (st:=lhs kept). pose (more:=lhs(rhs st)).
 apply (Board.next J E (num i));[exact(lhs st)| |exact more|exact(rhs kept)|exact(rhs(rhs st))|].
 - exact (StandardCapacity.prefix J (E 0) (S i) i ltac:(lia) more).
 - change (derives J(less_equal v0(lift(e 1))));rewrite <-(proj1 align);exact in_dom.
Qed.

Theorem numeral i : forall n G (e v:nat->term n) f names,
 names 0 < f -> agrees e v -> derives G(state e i (slot v(names 0))) ->
 derives G(read v(HLang.interpret (T.numeral i) f names)).
Proof.
 induction i as [|i ih];intros n G e v f names old align site.
 - change (derives G(read v(Q.every f(Q.no(Q.mem f (names 0)))))).
   apply (all _ _ _ _ _ site);intros J st fz;rewrite moved in st.
   change (derives J(neg(read(up v(reg f))(Q.mem f (names 0))))).
   rewrite (member _ _ _ _ (up_ok _ _ f align)),up_new,up_old by exact old.
   apply (Board.empty _ _ _ _ (lhs st) (lhs(rhs st)) (rhs(rhs st))).
   change (derives J(less_equal v0(lift(e 1))));rewrite <-(proj1 align);exact fz.
 - pose (next_fit:=lhs(rhs site)).
   pose (prior:=StandardCapacity.prefix G (e 0) (S i) i ltac:(lia) next_fit).
   eapply (open_cell G e (num i) _ _ site (lhs site) prior).
   intros J st cx;rewrite moved in st;rewrite rename_numeral in cx;rewrite read_ren.
   set (v' := Board.raised v). set (e' := Board.raised e).
   set (w := set v' (reg f) v0).
   pose (a' := raised_ok _ _ align). pose (aw := set_ok _ _ f v0 a').
   change (derives J(read v' (Q.no(Q.every f(Q.no(HLang.conjH
       (HLang.interpret (T.numeral i) (S f)(HLang.push f names))
       (Q.every (S f) (insertion (S f) f (names 0))))))))).
   apply (witness _ v' _ _ v0);[unfold v';rewrite (proj1 a');exact(lhs cx)|].
   apply conjH.
   + apply (ih _ _ e' w (S f) (HLang.push f names));[cbn;lia|exact aw|].
     change (derives J(state e' i (slot w f))). unfold w;rewrite set_new.
     apply conjunction_intro;[exact(lhs st)|]. apply conjunction_intro;[|exact cx].
     exact (StandardCapacity.prefix J (e' 0) (S i) i ltac:(lia) (lhs(rhs st))).
   + apply (successor_column J e' w (S f) i f (names 0));[lia|lia|exact aw| |].
     * unfold w;rewrite set_old by exact old;exact st.
     * unfold w;rewrite set_new;exact cx.
Qed.

Theorem axiom_at {n} G (e v:nat->term n) i (align:agrees e v)
 (world:derives G(Board.table e))(fit:derives G(less_equal (num i)(e 0))) :
 derives G(fm v(HLang.sentence(H.Ex(T.numeral i)))).
Proof.
 change (derives G(read v(HLang.interpret (H.Ex(T.numeral i)) 80 (fun _=>0)))).
 eapply (open_cell G e (num i) _ _ (conjunction_intro _ _ _ _ world fit) world fit).
 intros J kept cx;rewrite read_ren;rewrite rename_numeral in cx.
 change (derives J(conjunction (frename fsucc(Board.table e))
         (less_equal(lift(num i))(lift(e 0))))) in kept.
 rewrite Board.table_ren,rename_numeral in kept.
 set (v':=Board.raised v). set (e':=Board.raised e). pose (a':=raised_ok _ _ align).
 apply (witness J v' 80 (HLang.interpret (T.numeral i) 81 (HLang.push 80 (fun _=>0))) v0).
 - unfold v';rewrite (proj1 a');exact(lhs cx).
 - apply (numeral i _ _ e');[cbn;lia|apply set_ok;exact a'|].
   change (derives J(state e' i (slot(set v' (reg 80)v0)80)));rewrite set_new.
   exact (conjunction_intro _ _ _ _ (lhs kept) (conjunction_intro _ _ _ _ (rhs kept) cx)).
Qed.
Corollary from_checked {n} G (e:nat->term n) i :
 derives G(Board.table e) -> derives G(less_equal (num i)(e 0)) ->
 derives G(fm (view e)(HLang.sentence(H.Ex(T.numeral i)))).
Proof. exact (axiom_at G e (view e) i (view_ok e)). Qed.
Print Assumptions numeral.
Print Assumptions from_checked.
