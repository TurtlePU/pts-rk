(** Source H semantics with explicit R formulas for equality, membership and
    the graph of V. In each atomic template, slots 0 and 1 are operands and
    slots 2+i are the fixed model parameters. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Virtual.
From ClosedGen Require Import Physical Lookup.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Record signature:=Sig {eqn:stmt; member:stmt; graph:stmt}.
Definition args {n} (bank:nat->term n)(x y:term n)i:=match i with 0=>x|1=>y|S(S j)=>bank j end.
Definition raised {n}(bank:nat->term n)i:=trename fsucc(bank i).
Local Abbreviation tr := (trename fsucc).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable(fsucc fzero)).

Fixpoint resolve {n}(xs:list(term n))(word:term n)i v : formula n :=
 match xs,i with [],j=>slot j word v |x::_,0=>equal v x|_::ys,S j=>resolve ys word j v end.
Lemma resolve_sub {n m}(f:Fin n->term m) xs word i v:
 fsubst f(resolve xs word i v)=resolve(map(tsubst f)xs)(tsubst f word)i(tsubst f v).
Proof. revert i;induction xs;intros [|i];cbn [resolve map];try apply slot_sub;auto. Qed.
Fixpoint value L I {n}(bank:nat->term n)(xs:list(term n))(word:term n)(t:H.term)(v:term n):formula n:=
 match t with
 | H.Var i=>resolve xs word i v
 | H.Fn1 0 u=>existential(conjunction(guard L v0)(conjunction
     (value L I (raised bank)(liftv xs)(tr word)u v0)(fm(args(raised bank)v0(tr v))(graph I))))
 | _=>falsity end.
Definition atom L I {n}(bank:nat->term n) xs word u v r :=
 existential(conjunction(guard L v0)(conjunction(value L I (raised bank)(liftv xs)(tr word)u v0)
 (existential(conjunction(guard L v0)(conjunction(value L I (raised(raised bank))(liftv(liftv xs))(tr(tr word))v v0)
   (fm(args(raised(raised bank))v1 v0)r)))))).
Fixpoint direct L I {n}(bank:nat->term n)xs word (p:H.formula):formula n:=match p with
 | H.Eq u v=>atom L I bank xs word u v (eqn I)
 | H.Rel2 0 u v=>atom L I bank xs word u v (member I)
 | H.Imp a b=>implication(direct L I bank xs word a)(direct L I bank xs word b)
 | H.Not a=>neg(direct L I bank xs word a)
 | H.All a=>universal(implication(guard L v0)(direct L I (raised bank)(v0::liftv xs)(tr word)a))
 | _=>falsity end.
Lemma lift_map {n m}(f:Fin n->term m) xs:
 map(tsubst(lift_sub f))(liftv xs)=liftv(map(tsubst f)xs).
Proof. unfold liftv;rewrite !map_map;apply map_ext;apply lift_tm. Qed.
Lemma lift_r {n m}(f:Fin n->Fin m) xs:
 map(trename(weak f))(liftv xs)=liftv(map(trename f)xs).
Proof. unfold liftv;rewrite !map_map;apply map_ext;apply Cut.lift_rename. Qed.
Lemma raised_sub {n m}(f:Fin n->term m)b c (bc:forall i,tsubst f(b i)=c i):
 forall i,tsubst(lift_sub f)(raised b i)=raised c i.
Proof. intro i;unfold raised;now rewrite lift_tm,bc. Qed.
Lemma raised_ren {n m}(f:Fin n->Fin m)b c (bc:forall i,trename f(b i)=c i):
 forall i,trename(weak f)(raised b i)=raised c i.
Proof. intro i;unfold raised;now rewrite Cut.lift_rename,bc. Qed.
Local Ltac bank_sub := solve [assumption|apply raised_sub;bank_sub].
Local Ltac bank_ren := solve [assumption|apply raised_ren;bank_ren].
Lemma value_sub L I t {n} bank xs word v {m}(f:Fin n->term m)c
 (bc:forall i,tsubst f(bank i)=c i):
 fsubst f(value L I bank xs word t v)=value L I c(map(tsubst f)xs)(tsubst f word)t(tsubst f v).
Proof.
 revert n bank xs word v m f c bc;induction t;intros;cbn [value fsubst];try reflexivity.
 - apply resolve_sub.
 - destruct n;[|reflexivity]. cbn [fsubst value];unfold guard;rewrite Virtual.test_sub.
   rewrite IHt with(c:=raised c) by bank_sub;rewrite lift_map,lift_tm;f_equal;f_equal;f_equal.
   apply fm_sub;intros [|[|i]];cbn [args tsubst lift_sub fin_match];[reflexivity|apply lift_tm|apply raised_sub,bc].
Qed.
Lemma atom_sub L I {n} bank xs word u v r {m}(f:Fin n->term m)c (bc:forall i,tsubst f(bank i)=c i):
 fsubst f(atom L I bank xs word u v r)=atom L I c(map(tsubst f)xs)(tsubst f word)u v r.
Proof.
 unfold atom,guard;cbn [fsubst];rewrite !Virtual.test_sub.
 rewrite value_sub with(c:=raised c),value_sub with(c:=raised(raised c)) by bank_sub.
 rewrite !lift_map,!lift_tm;repeat f_equal;try reflexivity.
 apply fm_sub;intros [|[|i]];try reflexivity;apply raised_sub,raised_sub,bc.
Qed.
Lemma direct_sub L I p {n} b xs word {m}(f:Fin n->term m)c (bc:forall i,tsubst f(b i)=c i):
 fsubst f(direct L I b xs word p)=direct L I c(map(tsubst f)xs)(tsubst f word)p.
Proof.
 revert n b xs word m f c bc;induction p;intros;cbn [direct fsubst neg];try reflexivity.
 - apply atom_sub,bc.
 - destruct n;[apply atom_sub,bc|reflexivity].
 - now rewrite IHp1 with(c:=c),IHp2 with(c:=c).
 - now rewrite IHp with(c:=c).
 - unfold guard;rewrite Virtual.test_sub,IHp with(c:=raised c) by bank_sub.
   cbn [map];now rewrite lift_map,lift_tm.
Qed.
