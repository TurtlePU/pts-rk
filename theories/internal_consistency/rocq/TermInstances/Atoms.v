From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import GroundLogic.
From ModelChoice Require Moves.
From ModelQuery Require Import Physical World Syntax Binder Compiler.
From ModelData Require Lookup.
From HSepAdapter Require Named Graph Trace Spine.
From TermInstances Require Paths.
Import FirstOrder FunctionalSyntax.
Module C:=TableHierarchy.Check.
Local Abbreviation v s i := (s(Named.reg i)).
Local Abbreviation t f x := (trename(ren f)x).
Definition symbol isEq := if isEq:bool then C.same else C.mem.
Definition raw w isEq a b := if isEq:bool then @equal(dim w)a b else Graph.mem w a b.
Definition cell isEq m i n j k:=Spine.path m k i(fun l x=>Spine.path n l j(fun _ y=>symbol isEq x y)).
Lemma raw_ren {w j}(f:move w j)b x y:frename(ren f)(raw w b x y)=raw j b(t f x)(t f y).
Proof. destruct b;[reflexivity|unfold raw,Graph.mem,pred;now rewrite Lookup.row_ren,!fields]. Qed.
Lemma symbol_at w s b x y (fr:Named.fields w s):Named.atom s(symbol b x y)=raw w b(v s x)(v s y).
Proof. destruct b;[reflexivity|apply Named.mem_at,fr]. Qed.
Lemma replace w flag x y a b (l:proves w(equal x a))(r:proves w(equal y b)):
 proves w(raw w flag x y)->proves w(raw w flag a b).
Proof.
 destruct flag;[|exact(Lookup.move _ true _ _ _ _ _ _ l r)].
 exact(two_names _ (Language.Eq(Language.V 0)(Language.V 1)) _ _ _ _ l r).
Qed.
Lemma iff_intro w A B
 (fw:forall j(f:move w j),proves j(frename(ren f)A)->proves j(frename(ren f)B))
 (bw:forall j(f:move w j),proves j(frename(ren f)B)->proves j(frename(ren f)A)):proves w(iff A B).
Proof.
 apply conjunction_intro;apply implication_intro.
 - pose(h:=fw _ (wk w A));rewrite !Moves.form_id in h by reflexivity;apply h,here_rule.
 - pose(h:=bw _ (wk w B));rewrite !Moves.form_id in h by reflexivity;apply h,here_rule.
Qed.
Lemma write w s flag m i n j k a b (fr:Named.fields w s)(ik:i<k)(jk:j<k)
 (ta:Trace.path w m(v s i)a)(tb:Trace.path w n(v s j)b)(hit:proves w(raw w flag a b)):
 proves w(Named.atom s(cell flag m i n j k)).
Proof.
 apply(Paths.write_path m w s k i _ a ik fr ta). intros u l x kl xl fu hold ha.
 apply(Paths.write_path n w u l j _ b ltac:(lia) fu ltac:(rewrite hold by exact jk;exact tb)).
 intros v' l' y ll yl fv keep hb;rewrite(symbol_at w _ _ _ _ fv),keep by exact xl.
 now rewrite ha,hb.
Qed.
Lemma read w s flag m i n j k a b (fr:Named.fields w s)(ik:i<k)(jk:j<k)(laws:Graph.valid w)
 (ai:proves w(cap w 0(v s i)))(bj:proves w(cap w 0(v s j)))
 (ta:Trace.path w m(v s i)a)(tb:Trace.path w n(v s j)b)(input:proves w(Named.atom s(cell flag m i n j k))):
 proves w(raw w flag a b).
Proof.
 apply(Paths.open_path m w s k i _ _ ik fr ai input).
 intros v' f u l x kl xl fu hold xa pt second.
 pose(eq1:=Paths.unique m v' _ _ _ _ (Graph.moved f laws)(fit_move f _ _ ai)(fit_move f _ _ ai)
  (equality_refl _ _ _) pt (Trace.move m _ _ f _ _ ta)).
 rewrite raw_ren. apply(Paths.open_path n v' u l j _ _ ltac:(lia) fu
    ltac:(rewrite hold by exact jk;exact(fit_move f _ _ bj)) second).
 intros J g u' last y ll yl fu' keep yb qt done.
 rewrite raw_ren. rewrite(symbol_at J _ _ _ _ fu')in done.
 assert(eqX:proves J(equal(v u' x)(t g(t f a)))).
 { rewrite keep by exact xl;exact(transport g _ eq1). }
 assert(fit:proves J(cap J 0(t g(v u j))))by (rewrite hold by exact jk;exact(fit_move g _ _ (fit_move f _ _ bj))).
 assert(trace:Trace.path J n(t g(v u j))(t g(t f b))).
 { rewrite hold by exact jk;apply(Trace.move n _ _ g),(Trace.move n _ _ f),tb. }
 exact(replace J flag _ _ _ _ eqX (Paths.unique n J _ _ _ _ (Graph.moved g(Graph.moved f laws))
       fit fit (equality_refl _ _ _) qt trace) done).
Qed.
Lemma agree w s flag m i n j k a b (fr:Named.fields w s)(ik:i<k)(jk:j<k)(laws:Graph.valid w)
 (ai:proves w(cap w 0(v s i)))(bj:proves w(cap w 0(v s j)))
 (ta:Trace.path w m(v s i)a)(tb:Trace.path w n(v s j)b):
 proves w(iff(Named.atom s(cell flag m i n j k))(raw w flag a b)).
Proof.
 apply iff_intro;intros J f;rewrite Named.atom_move,raw_ren.
 - apply read;[exact(Named.fields_move f s fr)|exact ik|exact jk|exact(Graph.moved f laws)|
      exact(fit_move f _ _ ai)|exact(fit_move f _ _ bj)|exact(Trace.move m _ _ f _ _ ta)|exact(Trace.move n _ _ f _ _ tb)].
 - apply write;[exact(Named.fields_move f s fr)|exact ik|exact jk|exact(Trace.move m _ _ f _ _ ta)|exact(Trace.move n _ _ f _ _ tb)].
Qed.
Print Assumptions agree.
