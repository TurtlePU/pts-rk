(** Install separation for arbitrary Hw predicates when the final domain has
    a greatest named rank. The rank travels in the assignment word. The
    list of search predicates is fixed independently of its value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From RankCut Require Names Arithmetic.
From RankPrefix Require Bank Policy Family Bounded.
From RankFragment Require Import Reading Tuple Reference Assignment Binder Separation Limited.
From RankFragment Require Observer Filter.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition test {n} p(x:term n)(xs:list(term n)):=
 Limited.eval(Physical.rho xs 1)(L.push(x,Physical.rho xs 0)(Filter.parameters(tl(tl xs))))p.
Definition property(p:H.formula):Tuple.property.
Proof. refine {|Tuple.value:=fun n x xs=>test p x xs|};intros n m f x xs;unfold test.
 rewrite <-(Physical.rho_map (tsubst f)) by reflexivity.
 apply Limited.sub;intros [|i];unfold L.push,map_pair,Filter.parameters;cbn [fst snd];
 destruct xs as[|a [|b xs]];cbn [tl map];rewrite ?Physical.rho_map by reflexivity;reflexivity.
Defined.
Definition pattern p:=Observer.code(property p)(S(width p+width p)).
Definition menu ps:=Family.menu(map pattern ps).
Lemma raw {n} G menu p (t:term n)(x:name n)(v:nat->name n)
 (cl:derives G(Virtual.closed Stopped.law))(nm:holds G menu x)(args:valid G menu v)(kt:derives G(Arithmetic.K t)):
 derives G(iff(Policy.meaning(pattern p)(fst x)(Physical.pack(t::fields(width p)v)))
 (Limited.eval t(L.push x(Filter.parameters(fields(width p)v)))p)).
Proof.
 set(xs:=t::fields(width p)v);assert(safe:Tuple.safe G xs)by(constructor;[exact kt|apply(Assignment.paid _ menu);exact args]).
 unfold pattern;rewrite <-(Assignment.size(width p)v);change(S(length(fields(width p)v)))with(length xs).
 rewrite Observer.expansion;apply conjunction_intro;apply implication_intro.
 - pose(d:=Tuple.unpack (Observer.property_of(property p)) _ xs (under _ _ _ cl)(Forall_impl _ (fun a h=>under _ _ _ h)safe)(fst x)[] (here_rule _ _)).
   pose(res:=Observer.read_rank _ menu (property p)(fst x)(snd x)xs(under _ _ _ nm)d).
   destruct x;exact res.
 - apply Tuple.put;[apply under;exact cl|exact(Forall_impl _ (fun a h=>under _ _ _ h)safe)|].
   apply(Observer.write_rank _ menu (property p)(fst x)(snd x)xs(under _ _ _ nm)).
   destruct x;apply here_rule.
Qed.
Theorem on_menu {n} G ps p a(v:nat->name n)(top_name:name n)
 (listed:In(pattern p)ps)(cl:derives G(Virtual.closed Stopped.law))
 (args:valid G(Family.menu ps)v)(cap:holds G(Family.menu ps)top_name)
 (bound:derives G(Limited.upper(Family.menu ps)(snd top_name))):
 derives G(at_name(Family.menu ps)v(Theories.separation_formula(Bounded.term_of a)p)).
Proof.
 set(menu:=Family.menu ps);set(t:=snd top_name).
 apply(Separation.axiom_at G ps (pattern p) _ _ v (Physical.pack(t::fields(width p)v)) listed (term_valid _ _ v a args)).
 intros m J f inc x nm;pose(env:=move f v);pose(mt:=Limited.move_top G J menu t f inc (conj(rhs cap) bound)).
 pose(old:=Binder.same_name menu G J f inc top_name cap);pose(kt:=rhs(Names.fields J _ _ (rank _ menu _ _ old))).
 pose(pr:=raw J menu p (trename f t)x env(Stabilizer.closed_move _ _ _ _ _ inc cl)nm (fun i=>Binder.same_name _ G J f inc _ (args i))kt).
 rewrite Physical.pack_ren;cbn [map];rewrite Assignment.moved;fold env menu.
 rewrite <-(Assignment.relevant menu p x env);unfold Filter.body.
 destruct x as[x h];cbn [fst snd] in *.
 apply conjunction_intro;apply implication_intro.
 - apply(proj1(Limited.compare p _ menu (trename f t) _ (Limited.under_top _ _ _ _ mt))).
   eapply implication_elim;[apply under;exact(lhs pr)|apply here_rule].
 - eapply implication_elim;[apply under;exact(rhs pr)|].
   apply(proj2(Limited.compare p _ menu (trename f t) _ (Limited.under_top _ _ _ _ mt))),here_rule.
Qed.
Definition greatest {n} menu:formula n:=existential(existential(conjunction
 (Bank.name menu(variable(fsucc fzero))zv)(Limited.upper menu zv))).
Print Assumptions raw.
Print Assumptions on_menu.
