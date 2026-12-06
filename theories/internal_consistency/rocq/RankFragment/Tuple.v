(** Represent a finite list of free arithmetic coordinates by its polynomial
    assignment word. The interpretation of the coordinates stays in object R. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Virtual Moves Choice.
From GenRule Require Rule.
From ClosedCut Require Stopped Pair Carrier.
From ClosedGen Require Physical Lookup.
From Algebraic Require Selection.
From RankCut Require Arithmetic.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Local Abbreviation L:=Selection.law.
Definition twice {n}(x:term n):=sh(sh x).
Record property:={
 value:forall {n},term n->list(term n)->formula n;
 natural:forall {n m}(f:Fin n->term m)x xs,
 fsubst f(value x xs)=value(tsubst f x)(map(tsubst f)xs)
}.
Arguments value _ {n}.
Fixpoint decode (P:property) k {n}(x word:term n)(acc:list(term n)):formula n:=
 match k with
 |0=>value P x (rev acc)
 |S k=>universal(universal(implication
 (Pair.graph(twice word)(sh zv)zv)
 (decode P k(twice x)zv(sh zv::map twice acc))))
 end.
Lemma tdsub {n m}(f:Fin n->term m)x:
 tsubst(lift_sub(lift_sub f))(twice x)=twice(tsubst f x).
Proof. unfold twice;now rewrite !lift_tm. Qed.
Lemma graph_sub {n m}(f:Fin n->term m)w a b:
 fsubst f(Pair.graph w a b)=Pair.graph(tsubst f w)(tsubst f a)(tsubst f b).
Proof. reflexivity. Qed.
Lemma sub P k:forall {n m}(f:Fin n->term m)x w acc,
 fsubst f(decode P k x w acc)=decode P k(tsubst f x)(tsubst f w)(map(tsubst f)acc).
Proof. induction k;intros;cbn [decode fsubst].
 - rewrite natural,map_rev;reflexivity.
 - rewrite graph_sub,!tdsub,IHk,tdsub;cbn [map];rewrite !map_map.
   f_equal;f_equal;f_equal;f_equal;f_equal;apply map_ext;intro;apply tdsub.
Qed.
Lemma raised P k {n} x w acc:
 @frename n (S n) fsucc(decode P k x w acc)=decode P k(sh x)(sh w)(map (trename fsucc)acc).
Proof. rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))),sub.
 rewrite !(Rule.variable_terms fsucc _ (fun j=>eq_refl)).
 f_equal;apply map_ext;intro;apply Rule.variable_terms;reflexivity.
Qed.
Definition relation {n} P k (x h t:term n) acc:=decode P k x t (h::acc).
Lemma at_pair {n} G P k (x h t:term n) acc a b
 (eqh:derives G(equal h a))(eqt:derives G(equal t b)):
 derives G(relation P k x a b acc)->derives G(relation P k x h t acc).
Proof.
 assert(A:forall z,instantiate(decode P k (sh x)(sh b)(zv::map(trename fsucc)acc))z=
     relation P k x z b acc).
 { intro;unfold instantiate,relation;rewrite sub,!instance_shift_term;cbn [map tsubst fin_match];
   rewrite map_map;f_equal;f_equal;rewrite <-map_id;apply map_ext;intro;apply instance_shift_term. }
 assert(B:forall z,instantiate(decode P k(sh x)zv(map(trename fsucc)(h::acc)))z=
     relation P k x h z acc).
 { intro;unfold instantiate,relation;rewrite sub,instance_shift_term,map_map;f_equal;
   rewrite <-map_id;apply map_ext;intro;apply instance_shift_term. }
 intro v;rewrite <-(B t);eapply equality_replace;[apply eq_sym_rule;exact eqt|].
 rewrite B,<-(A h);eapply equality_replace;[apply eq_sym_rule;exact eqh|now rewrite A].
Qed.
Definition safe {n} G(xs:list(term n)):=Forall(fun x=>derives G(Arithmetic.K x))xs.
Lemma packed {n} G xs (cl:@derives n G(Virtual.closed Stopped.law))(args:safe G xs):
 derives G(Arithmetic.K(Physical.pack xs)).
Proof. induction args;[apply Carrier.zero_member,Choice.standard|apply Pair.extend;assumption]. Qed.
Local Ltac wk pr :=
 exact(Moves.proof _ _ pr _ fsucc _ (fun F H=>in_map _ _ _ H)).
Lemma forward P k {n} G (x w:term n) acc a b
 (g:derives G(Pair.graph w a b))(d:derives G(decode P (S k)x w acc)):
 derives G(relation P k x a b acc).
Proof.
 pose(d1:=universal_elim _ _ _ a d).
 cbn [decode]in d1;unfold instantiate in d1;cbn [fsubst]in d1.
 rewrite graph_sub,sub in d1;unfold twice in d1;rewrite !lift_tm,!instance_shift_term in d1;cbn [map]in d1.
 pose(d2:=universal_elim _ _ _ b d1);unfold instantiate in d2;cbn [fsubst]in d2.
 rewrite graph_sub,sub,!instance_shift_term in d2;cbn [map]in d2.
 refine (implication_elim _ _ _ _ _ g).
 unfold relation;rewrite !map_map, lift_tm,instance_shift_term in d2.
 replace (map _ acc) with acc in d2;[exact d2|].
 symmetry;rewrite <- (map_id acc) at 2;apply map_ext;intro y;unfold twice;rewrite lift_tm,!instance_shift_term;reflexivity.
Qed.
Lemma write P k {n} G (x a b:term n) acc
 (cl:derives G(Virtual.closed Stopped.law))(A:derives G(Arithmetic.K a))(B:derives G(Arithmetic.K b))
 (row:derives G(relation P k x a b acc)):
 derives G(decode P (S k)x(Pair.cons a b)acc).
Proof.
 apply universal_intro,universal_intro,implication_intro.
 match goal with |-derives (?M::?J)_=>pose(edge:=here_rule J M)end.
 match type of edge with derives ?J _ => assert(inc:Moves.include G J (fun j=>fsucc(fsucc j))) end.
 { intros F H;right;apply in_map_iff;exists(frename fsucc F);split;[|now apply in_map];
  apply Moves.form_comp;reflexivity. }
 assert(raise:forall (z:term n),trename(fun j=>fsucc(fsucc j))z=twice z).
 { intro;unfold twice;symmetry;apply Moves.term_comp;reflexivity. }
 pose(liftA:=Moves.proof _ _ A _ _ _ inc);pose(liftB:=Moves.proof _ _ B _ _ _ inc).
 pose(liftC:=Moves.proof _ _ (Pair.extend L G a b cl A B) _ _ _ inc).
 
 unfold Arithmetic.K,Physical.guard in liftA,liftB;unfold Carrier.member in liftC;rewrite Virtual.test_ren,raise in liftA,liftB,liftC.
 pose(both:=Pair.components L _ (twice a)(twice b)(sh zv)zv liftA liftB liftC edge).
 apply(at_pair _ P k (twice x)(sh zv)zv (map twice acc)(twice a)(twice b)(conjunction_left _ _ _ _ both)(conjunction_right _ _ _ _ both)).
 apply under.
 pose(r1:=Moves.proof _ _ row _ fsucc _ (fun F H=>in_map _ _ _ H)).
 pose(r2:=Moves.proof _ _ r1 _ fsucc _ (fun F H=>in_map _ _ _ H)).
 unfold relation in *;rewrite !raised in r2;cbn [map]in r2;rewrite (map_map _ _ acc) in r2;exact r2.
Qed.
Theorem unpack P {n} G xs (cl:@derives n G(Virtual.closed Stopped.law))(args:safe G xs):
 forall x acc, derives G(decode P(length xs)x(Physical.pack xs)acc) ->
 derives G(value P x(rev acc++xs)).
Proof. induction args as [|u l known args IHargs];intros x acc d;[rewrite app_nil_r;exact d|].
 pose(step:=forward P(length l)G x _ acc _ _ (Pair.written L _ _ _ known(packed _ _ cl args)) d).
 specialize(IHargs x(u::acc)step);cbn [rev]in IHargs;now rewrite <-app_assoc in IHargs.
Qed.
Theorem put P {n} G xs (cl:@derives n G(Virtual.closed Stopped.law))(args:safe G xs):
 forall x acc,derives G(value P x(rev acc++xs))->
 derives G(decode P(length xs)x(Physical.pack xs)acc).
Proof. induction args as [|u l known args IHargs];intros x acc d;[now rewrite app_nil_r in d|].
 apply write;[exact cl|exact known|exact(packed _ _ cl args)|].
 apply IHargs;cbn [rev];now rewrite <-app_assoc.
Qed.
Print Assumptions unpack.
Print Assumptions put.
