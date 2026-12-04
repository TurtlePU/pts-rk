(** Evaluate an arbitrary Hw formula on all gated names up to a parameter.
    The parameter is a term, so it remains free under every source binder. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Moves.
From GenRule Require Rule.
From RankExt Require Gate.
From RankPrefix Require Bank Bounded.
From RankFragment Require Import Reading Reference Binder.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition inside {n}(top x h:term n):=conjunction(Gate.name x h)(less_equal h top).
Fixpoint eval {n}(top:term n)(v:nat->name n)(p:H.formula):formula n:=match p with
|H.Imp a b=>implication(eval top v a)(eval top v b)
|H.Not a=>neg(eval top v a)
|H.All a=>universal(universal(implication(inside(Tuple.twice top)(variable(fsucc fzero))zv)
 (eval(Tuple.twice top)(Reading.extend v)a)))
|_=>at_name [] v p end.
Lemma sub p : forall {n m}(f:Fin n->term m) t v w,(forall i,map_pair(tsubst f)(v i)=w i)->
 fsubst f(eval t v p)=eval(tsubst f t)w p.
Proof.
 induction p as[a b|j a|j a b|j a b c|p hp q hq|p hp|p hp];intros n m f t v w eq;
 cbn [eval fsubst neg];try (apply Reading.sub;exact eq).
 - now rewrite (hp _ _ f t _ _ eq),(hq _ _ f t _ _ eq).
 - unfold neg;cbn [fsubst];now rewrite(hp _ _ f t _ _ eq).
 - unfold inside;cbn [fsubst tsubst fin_match lift_sub];rewrite Gate.name_sub,Tuple.tdsub;f_equal;f_equal;f_equal.
   rewrite <-Tuple.tdsub;apply hp;intros [|i];[reflexivity|]. unfold Reading.extend,L.push,map_pair;cbn [fst snd];rewrite !Tuple.tdsub,<-eq;reflexivity.
Qed.
Definition upper {n} menu (t:term n):=universal(universal(implication
 (Bank.name menu(variable(fsucc fzero))zv)(less_equal zv(Tuple.twice t)))).
Lemma upper_sub {n m} menu (t:term n)(f:Fin n->term m):
 fsubst f(upper menu t)=upper menu(tsubst f t).
Proof. unfold upper;cbn [fsubst];rewrite name_sub,Tuple.tdsub;reflexivity. Qed.
Lemma upper_ren {n m} menu(t:term n)(f:Fin n->Fin m):
 frename f(upper menu t)=upper menu(trename f t).
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),upper_sub;
 now rewrite (Rule.variable_terms f _ (fun _=>eq_refl)). Qed.
Definition top {n} G menu (t:term n):=derives G(Bank.range menu t) /\ derives G(upper menu t).
Lemma move_top {n m} G J menu (t:term n)(f:Fin n->Fin m)(inc:Moves.include G J f):
 top G menu t->top J menu(trename f t).
Proof. intros [r b];split;[rewrite <-Bank.range_ren;exact(Moves.proof _ _ r _ _ _ inc)|rewrite <-upper_ren;exact(Moves.proof _ _ b _ _ _ inc)]. Qed.
Lemma lower {n} G menu(t x h:term n)(ceil:derives G(upper menu t))(nm:derives G(Bank.name menu x h)):
 derives G(less_equal h t).
Proof. pose(a:=universal_elim _ _ _ x ceil);unfold upper,instantiate in a;cbn [fsubst]in a;rewrite name_sub in a.
 pose(b:=universal_elim _ _ _ h a);unfold instantiate in b;cbn [fsubst]in b;rewrite name_sub in b.
 unfold Tuple.twice in b;rewrite lift_tm,!instance_shift_term in b.
 cbn [tsubst lift_sub fin_match] in b;rewrite instance_shift_term in b.
 exact(implication_elim _ _ _ _ b nm). Qed.
Lemma twice_top {n} G menu(t:term n)(tp:top G menu t):
 top(map(frename fsucc)(map(frename fsucc)G))menu(Tuple.twice t).
Proof. unfold Tuple.twice;do 2 (eapply move_top;[intros F H;apply in_map;exact H|]);exact tp. Qed.
Lemma under_top {n} G menu(t:term n) A:top G menu t->top(A::G)menu t.
Proof. intros [r b];split;apply under;assumption. Qed.
(** Swapping the two readings in the induction hypothesis handles negative
    occurrences. Neither direction assumes agreement of formula truth. *)
Theorem compare p:forall {n} G menu (t:term n) v,top G menu t->
 (derives G(eval t v p)->derives G(at_name menu v p)) /\
 (derives G(at_name menu v p)->derives G(eval t v p)).
Proof.
 induction p as[a b|j a|[|j]a b|j a b c|p hp q hq|p hp|p hp];intros n G menu t v tp;
 try (split;exact(fun x=>x)).
 - split;intro d;apply implication_intro.
   + apply(proj1(hq _ _ menu t v (under_top _ _ _ _ tp)));eapply implication_elim;[apply under;exact d|].
     apply(proj2(hp _ _ menu t v (under_top _ _ _ _ tp))),here_rule.
   + apply(proj2(hq _ _ menu t v (under_top _ _ _ _ tp)));eapply implication_elim;[apply under;exact d|].
     apply(proj1(hp _ _ menu t v (under_top _ _ _ _ tp))),here_rule.
 - split;intro d;apply implication_intro;eapply implication_elim;try (apply under;exact d).
   + apply(proj2(hp _ _ menu t v (under_top _ _ _ _ tp))),here_rule.
   + apply(proj1(hp _ _ menu t v (under_top _ _ _ _ tp))),here_rule.
 - pose(next:=twice_top _ _ _ tp);split;intro d;apply universal_intro,universal_intro,implication_intro;
   match goal with |-derives (?N::?J)_=>pose(born:=here_rule J N);pose(env:=under_top J menu _ N next)end.
   + apply(proj1(hp _ _ menu _ (Reading.extend v)env)).
     eapply implication_elim;[apply under;exact(Bounded.fresh_body _ _ (Bounded.fresh_body _ _ d))|].
     apply conjunction_intro;[exact(lhs born)|exact(lower _ menu _ _ _ (proj2 env) born)].
   + apply(proj2(hp _ _ menu _ (Reading.extend v)env)).
     eapply implication_elim;[apply under;exact(Bounded.fresh_body _ _ (Bounded.fresh_body _ _ d))|].
     apply conjunction_intro;[exact(lhs born)|exact(Bank.inherit _ menu _ _ (proj1 env)(rhs born))].
Qed.
Print Assumptions compare.
