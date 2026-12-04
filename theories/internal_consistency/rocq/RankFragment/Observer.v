From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From RankCut Require Names Arithmetic.
From RankExt Require Gate.
From RankPrefix Require Bank Policy Bounded.
From RankFragment Require Import Reading Quote Tuple Reference.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
(** A numerical pattern may use the unique gate rank of its observer.
    The client supplies its calculation at x on the list rank :: parameters. *)
Definition body {n}(p:Tuple.property)(x h:term n) xs:=Tuple.value p x(h::xs).
Lemma body_sub {n m} p(s:Fin n->term m)x h xs:
 fsubst s(body p x h xs)=body p(tsubst s x)(tsubst s h)(map(tsubst s)xs).
Proof. apply Tuple.natural. Qed.
Lemma body_ren {n m} p(s:Fin n->Fin m) x h xs:
 frename s(body p x h xs)=body p(trename s x)(trename s h)(map(trename s)xs).
Proof. rewrite <-(GenRule.Rule.variable_formulas _ _ s _ (fun j=>@eq_refl _ (variable(s j)))),body_sub;
 rewrite !(GenRule.Rule.variable_terms s _ (fun j=>eq_refl));f_equal;apply map_ext;intro;apply GenRule.Rule.variable_terms;reflexivity.
Qed.
Definition observes {n} p (x:term n) xs:=universal(implication(Gate.name(sh x)zv)
 (body p(sh x)zv(map(trename fsucc)xs))).
Definition property_of (p:Tuple.property):Tuple.property.
Proof. refine {|Tuple.value:=fun n x xs=>observes p x xs|};intros;unfold observes;cbn [fsubst];
 rewrite Gate.name_sub,body_sub,!lift_tm,!map_map;f_equal;f_equal;f_equal;apply map_ext;intro;apply lift_tm.
Defined.
Lemma opened {n} p (x h:term n) xs:
 instantiate(body p(sh x)zv(map(trename fsucc)xs))h=body p x h xs.
Proof. unfold instantiate;rewrite body_sub,instance_shift_term,map_map;f_equal.
 rewrite <-(map_id xs)at 2;apply map_ext;intro;apply instance_shift_term. Qed.
Lemma read_rank {n} G menu p (x h:term n) xs (nm:derives G(Bank.name menu x h))(obs:derives G(observes p x xs)):
 derives G(body p x h xs).
Proof. pose(d:=universal_elim _ _ _ h obs);clearbody d;unfold observes in d;change (derives G(implication
 (instantiate(Gate.name(sh x)zv)h)(instantiate(body p(sh x)zv(map(trename fsucc)xs))h)))in d.
 rewrite opened in d;unfold instantiate in d;rewrite Gate.name_sub,instance_shift_term in d;exact(implication_elim _ _ _ _ d(lhs nm)).
Qed.
Lemma write_rank {n} G menu p (x h:term n) xs (nm:derives G(Bank.name menu x h))(d:derives G(body p x h xs)):
 derives G(observes p x xs).
Proof. apply universal_intro,implication_intro.
 match goal with |-derives (?M::?J)_=>pose(other:=here_rule J M)end.
 pose(old:=Bounded.raised_name G menu x h nm).
 pose(eq:=Names.unique _ (sh x)(sh h)zv (under _ _ _ (rank _ menu _ _ old))(lhs other)).
 rewrite <-(opened p (sh x)zv(map(trename fsucc)xs));eapply equality_replace;[exact eq|].
 rewrite opened;apply under;rewrite <-body_ren.
 exact(Moves.proof _ _ d _ fsucc _ (fun F H=>in_map _ _ _ H)).
Qed.
Definition code p k:=Quote.binary(Tuple.decode(property_of p)k(variable fzero)(variable(fsucc fzero))[]).
Lemma expansion {n} p k (x w:term n):
 Policy.meaning(code p k)x w=Tuple.decode(property_of p)k x w [].
Proof. change(fsubst(Quote.two x w)(Tuple.decode(property_of p)k zv(variable(fsucc fzero))[])=Tuple.decode(property_of p)k x w []);
 rewrite Tuple.sub;reflexivity. Qed.
