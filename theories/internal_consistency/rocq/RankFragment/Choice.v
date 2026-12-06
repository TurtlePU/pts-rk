(** The ambient library pays for each rank-capped reading. The second library
    pays for the actual ambient reading. An omitted ambient name provides a
    usable ceiling. If none is omitted, the second library serves every
    ambient base directly. Both libraries are fixed before any assignment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From UniformTarget Require Cut.
From RankCut Require Names Arithmetic.
From RankPrefix Require Bank Policy Family Bounded.
From RankFragment Require Import Reading Reference Assignment Binder Separation Limited.
From RankFragment Require Maximum Slice SliceBinder Observer Filter.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition reference ps:=Maximum.menu ps.
Definition property (ps:list H.formula)(p:H.formula):Tuple.property.
Proof. refine {|Tuple.value:=fun n x xs=>Filter.body(reference ps)p x(Physical.rho xs 0)(tl xs)|}.
 intros n m f x xs;destruct xs as[|h xs];cbn [tl map Physical.rho];rewrite Filter.body_sub;reflexivity. Defined.
Definition pattern ps p:=Observer.code(property ps p)(width p+width p).
Definition policies ps:=map(pattern ps)ps.
Definition tests ps:=Family.menu(policies ps).
Definition gap {n} ps (a:name n):=conjunction(Bank.name(reference ps)(fst a)(snd a))(neg(Bank.name(tests ps)(fst a)(snd a))).
Definition missing {n} ps:formula n:=existential(existential(gap ps(variable(fsucc fzero),zv))).
Lemma gap_sub {n m} ps(f:Fin n->term m)a:fsubst f(gap ps a)=gap ps(map_pair(tsubst f)a).
Proof. unfold gap,neg;cbn [fsubst fst snd map_pair];now rewrite !name_sub. Qed.
Lemma missing_sub {n m} ps(f:Fin n->term m):fsubst f(@missing n ps)=@missing m ps.
Proof. unfold missing;cbn [fsubst];rewrite gap_sub;reflexivity. Qed.
Lemma missing_ren {n m} ps(f:Fin n->Fin m):frename f(@missing n ps)=@missing m ps.
Proof. rewrite <-(GenRule.Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),missing_sub;reflexivity. Qed.
Lemma insert {n} G ps(x:name n)(g:derives G(gap ps x)):derives G(missing ps).
Proof. destruct x as[x h];apply(existential_intro _ _ _ x);unfold instantiate;cbn [fsubst];rewrite gap_sub.
 apply(existential_intro _ _ _ h);unfold instantiate;rewrite gap_sub;unfold map_pair;cbn [fst snd tsubst lift_sub fin_match];rewrite instance_shift_term;exact g. Qed.
Lemma included {n} G ps(x:name n)(no:derives G(neg(missing ps)))(nm:holds G(reference ps)x):holds G(tests ps)x.
Proof. apply classical,implication_intro;eapply implication_elim;[apply under;exact no|].
 apply(insert _ ps x),conjunction_intro;[apply under;exact nm|apply here_rule]. Qed.
Lemma standard_below {n} G ps(x:name n)j(cl:derives G(Virtual.closed Stopped.law))(g:derives G(gap ps x)):
 derives G(less_equal(numeral(HierarchyTest.Readback.rank j))(snd x)).
Proof.
 pose(std:=Bank.standard G(tests ps)j cl).
 pose(na:=lhs g);pose(gc:=RankCut.Geometry.order_rank _ _ _ (rank _ (reference ps) _ _ na)).
 eapply disjunction_elim;[exact(Cut.compare_at _ _ (numeral(HierarchyTest.Readback.rank j)) gc)|apply here_rule|].
 apply source_ex_falso;eapply implication_elim;[apply under;exact(rhs g)|].
 apply conjunction_intro;[apply under;exact(lhs na)|eapply Bank.inherit;[apply under;exact(rhs std)|apply here_rule]].
Qed.
Lemma agreement {n} G ps p (v:nat->name n)(cl:derives G(Virtual.closed Stopped.law))(args:valid G(reference ps)v):
 semantic(reference ps)G(Physical.pack(fields(width p)v))(pattern ps p)v p.
Proof.
 intros m J f inc x nm;pose(env:=move f v);pose(cl':=Stabilizer.closed_move _ _ _ _ _ inc cl).
 assert(ok:valid J(reference ps)env)by(intro;apply(Binder.same_name _ G J f inc),args).
 rewrite Physical.pack_ren,Assignment.moved;fold env;rewrite <-(Assignment.relevant (reference ps)p x env).
 unfold pattern;rewrite <-(Assignment.size(width p)env),Observer.expansion.
 set(xs:=fields(width p)env);pose(paid:=Assignment.paid _ _ (width p) _ ok).
 apply conjunction_intro;apply implication_intro.
 - pose(d:=Tuple.unpack (Observer.property_of(property ps p)) _ xs (under _ _ _ cl')(Forall_impl _ (fun a h=>under _ _ _ h)paid)(fst x)[] (here_rule _ _)).
   exact(Observer.read_rank _ _ (property ps p)_ _ _ (under _ _ _ nm)d).
 - apply Tuple.put;[apply under;exact cl'|exact(Forall_impl _ (fun a h=>under _ _ _ h)paid)|].
   apply(Observer.write_rank _ _ (property ps p)(fst x)(snd x)xs(under _ _ _ nm)),here_rule.
Qed.
Theorem ambient {n} G ps p a(v:nat->name n)(listed:In p ps)(cl:derives G(Virtual.closed Stopped.law))
 (args:valid G(reference ps)v)(no:derives G(neg(missing ps))):
 derives G(at_name(reference ps)v(Theories.separation_formula(Bounded.term_of a)p)).
Proof.
 pose(b:=term_at v(Bounded.term_of a));pose(nb:=term_valid _ _ v a args).
 apply(axiom_with G _ (pattern ps p) _ _ v _ nb (agreement G ps p v cl args)).
 intros Z go;apply(Subset.bounded_choice G (policies ps)(pattern ps p)(fst b)(snd b)(Physical.pack(fields(width p)v)) Z (in_map _ _ _ listed)(included _ ps b no nb)).
 intros m J f inc y r nm fee eq;apply(go _ _ _ inc y r);[|exact eq].
 pose(old:=Binder.same_name _ G J f inc b nb).
 exact(conjunction_intro _ _ _ _ (lhs nm)(Bank.inherit _ _ _ _ (rhs old)fee)).
Qed.
Definition admissible {n} ps(model:option(name n)):formula n:=match model with None=>neg(missing ps)|Some top=>gap ps top end.
Definition has_name {n} ps(model:option(name n))(x:name n):formula n:=match model with
 |None=>Bank.name(reference ps)(fst x)(snd x)|Some c=>Limited.inside(snd c)(fst x)(snd x)end.
Definition read {n} ps(model:option(name n))v p:formula n:=match model with
 |None=>at_name(reference ps)v p|Some c=>Limited.eval(snd c)v p end.
Theorem separate {n} G ps model p a(v:nat->name n)(listed:In p ps)(cl:derives G(Virtual.closed Stopped.law))
 (chosen:derives G(admissible ps model))(args:forall i,derives G(has_name ps model(v i))):
 derives G(read ps model v(Theories.separation_formula(Bounded.term_of a)p)).
Proof. destruct model as[c|];[apply(Slice.separation G _ p a v c (in_map _ _ _ listed) cl(lhs chosen)args)|apply ambient;assumption]. Qed.
Theorem standard {n} G ps(model:option(name n)) j(cl:derives G(Virtual.closed Stopped.law))(use:derives G(admissible ps model)):
 derives G(has_name ps model(numeral j,numeral(HierarchyTest.Readback.rank j))).
Proof. destruct model as[c|];[apply conjunction_intro;[apply RankExt.Gate.standard;exact cl|apply(standard_below G ps c j cl use)]|
 apply Bank.standard;exact cl]. Qed.
Print Assumptions standard.
Print Assumptions separate.
