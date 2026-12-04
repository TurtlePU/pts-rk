From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From ModelQuery Require Import World Syntax.
From TableHierarchy Require Language Check.
From Algebraic Require Lines.
From HSepAdapter Require Named Spine Trace Graph.
From TermInstances Require Atoms.
From EqualityLines Require Values.
Import ListNotations FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax. Module L:=TableHierarchy.Language. Module C:=TableHierarchy.Check.
Definition formula {n} (s:nat->term n) k env p := Named.atom s(L.interpret p k env).
Definition params {n} (s:nat->term n) (env:nat->nat) i := s(Named.reg(env i)).
Record site w s k env : Prop := Site {
 frame:Named.fields w s;
 fresh:forall i,env i<k;
 fit:forall i,proves w(cap w 0(params s env i));
 graph:Graph.valid w }.
Lemma moved {w j} (f:move w j)s k env (h:site w s k env) :site j(Named.moved f s) k env.
Proof. destruct h as [fr names bounds law];constructor.
 - exact(Named.fields_move f _ fr).
 - exact names.
 - intro i;exact(Graph.cap_move f _ (bounds i)).
 - exact(Graph.moved f law).
Qed.
Definition atom b := if b:bool then H.Eq else Theories.mem.
Lemma path_ext m : forall j i c d,(forall l x,c l x=d l x)->Spine.path m j i c=Spine.path m j i d.
Proof. induction m;intros;cbn [Spine.path];[auto|now rewrite IHm with (d:=d)]. Qed.
Lemma literal flag m i n j k env :
 L.interpret (atom flag(Spine.term m i)(Spine.term n j)) k env = Atoms.cell flag m(env i)n(env j)k.
Proof.
 destruct flag;cbn [atom L.interpret Theories.mem];rewrite Spine.read;unfold Atoms.cell;
 apply path_ext;intros;apply Spine.read.
Qed.
Lemma atomic w s k env flag t u x y (area:site w s k env)
 (a:Values.value w(params s env)t x)(b:Values.value w(params s env)u y):
 proves w(iff (formula s k env(atom flag t u))(Atoms.raw w flag x y)).
Proof.
 destruct a as [m[i[-> [path _]]]],b as [n[j[-> [trail _]]]].
 unfold formula;rewrite literal;destruct area as [fr names bounds law].
 exact(Atoms.agree w s flag m(env i)n(env j)k x y fr(names i)(names j)law(bounds i)(bounds j)path trail).
Qed.
Theorem line w ts p (wf:Forall (fun t=>Theories.term_wf Theories.TH t=true)ts)
 (law:Graph.valid w)
 (write:forall j s k env,site j s k env -> Values.values j(params s env)ts->proves j(formula s k env p)):
 Lines.valid w p.
Proof.
 intros j f s k env fr names bounds. pose(area:=Site j s k env fr names bounds (Graph.moved f law)).
 apply(Values.select ts wf j (params s env)(formula s k env p)(Graph.moved f law)bounds).
 intros l g chosen;unfold formula;rewrite Named.atom_move.
 exact(write l _ k env (moved g s k env area) chosen).
Qed.
Print Assumptions atomic.
Print Assumptions line.
