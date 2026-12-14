(** Four literal logical schemes. Equality and membership operate on the
    R representatives chosen for the original source terms. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelQuery Require Import World Syntax Compiler.
From ModelData Require Lookup.
From Algebraic Require Lines.
From HSepAdapter Require Named Graph Trace Positive.
From TermInstances Require Atoms.
From EqualityLines Require Values At.
Import ListNotations FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax.
Local Abbreviation wf t := (Theories.term_wf Theories.TH t=true).
Local Abbreviation mp f x := (implication_elim _ _ _ _ f x).
Local Abbreviation leftp f := (conjunction_left _ _ _ _ f).
Local Abbreviation rightp f := (conjunction_right _ _ _ _ f).
Local Ltac inside := first [left;reflexivity|right;inside].
Local Ltac chosen values t x evidence := destruct(values t ltac:(inside)) as [x evidence].

Theorem refl w a (wa:wf a)(law:Graph.valid w) : Lines.valid w(H.Eq a a).
Proof.
 apply(At.line w [a]);[repeat constructor;assumption|exact law|].
 intros j s k env area values. chosen values a x ax.
 exact(mp(rightp(At.atomic j s k env true a a x x area ax ax))(equality_refl _ _ x)).
Qed.

Theorem euclid w a b c (wa:wf a)(wb:wf b)(wc:wf c)(law:Graph.valid w) :
 Lines.valid w(H.Imp(H.Eq a b)(H.Imp(H.Eq a c)(H.Eq b c))).
Proof.
 apply(At.line w [a;b;c]);[repeat constructor;assumption|exact law|].
 intros j s k env area values. chosen values a x ax. chosen values b y byv. chosen values c z cz.
 pose (ab:=At.atomic j s k env true a b x y area ax byv).
 pose (ac:=At.atomic j s k env true a c x z area ax cz).
 pose (bc:=At.atomic j s k env true b c y z area byv cz).
 refine(mp(rightp(Compiler.imp_map _ _ _ _ _ ab (Compiler.imp_map _ _ _ _ _ ac bc))) _).
 apply implication_intro,implication_intro.
 apply(Atoms.replace (push(push j(equal x y))(equal x z)) true x z y z).
 - apply under,here_rule.
 - apply equality_refl.
 - apply here_rule.
Qed.

Lemma trace_under m : forall w A x y,Trace.path w m x y->Trace.path(push w A)m x y.
Proof.
 induction m;intros w P x y path;[exact path|].
 destruct path as [z [fit [edge tail]]]. exists z;split;[apply under,fit|split;[apply under,edge|apply IHm,tail]].
Qed.
Lemma value_under w A env t x : Values.value w env t x->Values.value(push w A)env t x.
Proof. intros [m[i[shape[path fit]]]];exists m,i;split;[exact shape|split;[apply trace_under,path|apply under,fit]]. Qed.
Lemma area_under w A s k env : At.site w s k env->At.site(push w A)s k env.
Proof. intros [fr names bounds law];constructor;[exact fr|exact names|intro;apply under,bounds|apply under,law]. Qed.

Theorem function1 w a b (wa:wf a)(wb:wf b)(law:Graph.valid w):
 Lines.valid w(H.Imp(H.Eq a b)(H.Eq(Theories.vh a)(Theories.vh b))).
Proof.
 apply(At.line w [a;b]);[repeat constructor;assumption|exact law|].
 intros j s k env area values. chosen values a x ax. chosen values b y byv.
 pose (A:=At.formula s k env(H.Eq a b)). set(j':=push j A).
 apply implication_intro.
 change (proves j'(At.formula s k env(H.Eq(Theories.vh a)(Theories.vh b)))).
 pose (area':=area_under j A s k env area).
 pose (ax':=value_under j A _ a x ax). pose (by':=value_under j A _ b y byv).
 pose (same:=mp(leftp(At.atomic j' s k env true a b x y area' ax' by'))(here_rule (ctx j) A)).
 assert (fit:proves j'(cap j' 0 x)) by (pose proof ax' as copy;destruct copy as [m[i[_[_ h]]]];exact h).
 apply(Graph.choose j' x (At.formula s k env(H.Eq(Theories.vh a)(Theories.vh b))) (At.graph _ _ _ _ area') fit).
 intros l f z small edge.
 refine(eq_rect _ (proves l) _ _ (eq_sym(Named.atom_move f s (At.L.interpret (H.Eq(Theories.vh a)(Theories.vh b))k env)))).
 pose (new:=At.moved f _ _ _ area').
 pose (xf:=trename(ren f)x). pose (yf:=trename(ren f)y).
 assert (other:proves l(Graph.image l yf z)) by
  (apply (Lookup.move _ true _ _ xf z yf z (transport f _ same)(equality_refl _ _ z));exact edge).
 pose (va:=Values.successor l _ a xf z (Values.carry f _ _ _ ax')small edge).
 pose (vb:=Values.successor l _ b yf z (Values.carry f _ _ _ by')small other).
 exact(mp(rightp(At.atomic l _ k env true (Theories.vh a)(Theories.vh b)z z new va vb))(equality_refl _ _ z)).
Qed.

Theorem relation2 w a b c d (wa:wf a)(wb:wf b)(wc:wf c)(wd:wf d)(law:Graph.valid w):
 Lines.valid w(H.Imp(H.Eq a b)(H.Imp(H.Eq c d)(H.Iff(Theories.mem a c)(Theories.mem b d)))).
Proof.
 apply(At.line w [a;b;c;d]);[repeat constructor;assumption|exact law|].
 intros j s k env area values. chosen values a x ax. chosen values b y byv.
 chosen values c z cz. chosen values d u du.
 pose (ab:=At.atomic j s k env true a b x y area ax byv).
 pose (cd:=At.atomic j s k env true c d z u area cz du).
 pose (l:=At.atomic j s k env false a c x z area ax cz).
 pose (r:=At.atomic j s k env false b d y u area byv du).
 pose (fw:=Compiler.imp_map _ _ _ _ _ l r). pose (bw:=Compiler.imp_map _ _ _ _ _ r l).
 pose (meet:=Compiler.not_map _ _ _ (Compiler.imp_map _ _ _ _ _ fw (Compiler.not_map _ _ _ bw))).
 refine(mp(rightp(Compiler.imp_map _ _ _ _ _ ab (Compiler.imp_map _ _ _ _ _ cd meet))) _).
 apply implication_intro,implication_intro,Positive.pack;apply implication_intro.
 - apply (Lookup.move _ true _ _ x z y u);[apply under,under,here_rule|apply under,here_rule|apply here_rule].
 - apply (Lookup.move _ true _ _ y u x z);[apply eq_sym_rule,under,under,here_rule|apply eq_sym_rule,under,here_rule|apply here_rule].
Qed.
Print Assumptions refl.
Print Assumptions euclid.
Print Assumptions function1.
Print Assumptions relation2.
