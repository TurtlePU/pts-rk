(** Instances of the two literal quantifier axiom tags at every admitted
    assignment and every subsequent proof context of the selected diagram. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelQuery Require Import World Syntax.
From HSepAdapter Require Named Graph Trace Spine Writer.
From Algebraic Require Lines.
From LineInstantiate Require Import Frame Formula Unused.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Module T:=Hw.Theories.
Local Abbreviation use d a := (implication_elim _ _ _ _ d a).
Lemma inst_at w (s:site w)p t (laws:Graph.valid w)(lang:T.formula_wf T.TH p=true)
 (wf:T.term_wf T.TH t=true)(all:proves w(read s(H.All p))):proves w(read s(H.subst0 t p)).
Proof.
 destruct(Spine.classified _ wf)as[m[i ->]].
 apply(Trace.choose m w (value s i) _ laws(fit s i));intros j f y ok trace.
 rewrite read_move. set(s':=moved f s).
 assert(c:connects(bind s' y ok)s'(H.single(Spine.term m i))).
 { intros [|k];[exists m,i|exists 0,k];split;try reflexivity.
   - rewrite head;exact trace.
   - cbn [Trace.path];rewrite tail;reflexivity. }
 pose proof(substitution p lang j _ _ _ (Graph.moved f laws)c)as equiv.
 apply (implication_elim _ _ _ _ (conjunction_left _ _ _ _ equiv)).
 apply(@apply_all j s' p y ok). pose proof(transport f _ all)as d;now rewrite read_move in d.
Qed.
Lemma vac_at w (s:site w)p (laws:Graph.valid w)(lang:T.formula_wf T.TH p=true)
 (body:proves w(read s p)):proves w(read s(H.All(H.ren S p))).
Proof.
 rewrite H.ren_as_subst.
 apply (Writer.all_at w (store s)(next s) _ (frame s)). intros j f x ok.
 set(s':=moved f s).
 assert(c:connects s'(bind s' x ok)(fun i=>H.Var(S i))).
 { intro i;exists 0,(S i);split;[reflexivity|cbn [Trace.path];apply tail]. }
 pose proof(substitution p lang j _ _ _ (Graph.moved f laws)c)as equiv.
 apply (implication_elim _ _ _ _ (conjunction_left _ _ _ _ equiv)).
 pose proof(transport f _ body)as d;now rewrite read_move in d.
Qed.
Theorem instantiate w p t out (laws:Graph.valid w)
 (ok:T.axiom_formula T.THFinite(T.LInstantiate p t)=Some out):Lines.valid w out.
Proof.
 change(T.guard(T.formula_wf T.THFinite(H.Imp(H.All p)(H.subst0 t p))) (H.Imp(H.All p)(H.subst0 t p))=Some out)in ok.
 apply T.guard_some in ok as[wf <-];rewrite Unused.hformula in wf.
 cbn [T.formula_wf]in wf;apply andb_true_iff in wf as[old new].
 rewrite(Unused.repair p t new).
 intros j f v n vars frame live paid. set(A:=Named.atom v (L.interpret(H.All p)n vars)).
 apply implication_intro. pose(k:=World.push j A).
 pose(s:=Site k v n vars frame live (fun i=>under _ _ _ (paid i))).
 exact(inst_at k s p (Unused.fill t) (under _ _ _ (Graph.moved f laws)) old (Unused.filled t) (here_rule _ A)).
Qed.
Theorem vacuous w p out (laws:Graph.valid w)
 (ok:T.axiom_formula T.THFinite(T.LVacuous p)=Some out):Lines.valid w out.
Proof.
 change(T.guard(T.formula_wf T.THFinite(H.Imp p(H.All(H.ren S p)))) (H.Imp p(H.All(H.ren S p)))=Some out)in ok.
 apply T.guard_some in ok as[wf <-];rewrite Unused.hformula in wf.
 cbn [T.formula_wf]in wf;apply andb_true_iff in wf as[old _].
 intros j f v n vars frame live paid. set(A:=Named.atom v(L.interpret p n vars)).
 apply implication_intro. pose(k:=World.push j A).
 pose(s:=Site k v n vars frame live (fun i=>under _ _ _ (paid i))).
 exact(vac_at k s p (under _ _ _ (Graph.moved f laws)) old (here_rule _ A)).
Qed.
Print Assumptions instantiate.
Print Assumptions vacuous.
