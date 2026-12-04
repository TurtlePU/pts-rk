(** The same interpretation and the same branch selector for the two literal
    universally closed Hw axioms. The finite-table branch is inherited. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From Uniform Require Language Selector.
From HierarchyTest Require Graphs Language.
From TableHierarchy Require Language.
From UniformLogic Require Branch.
From ClosedCut Require Stopped Finite Pair.
From ModelChoice Require Virtual Selected.
From ModelPacking Require Registers.
From Algebraic Require Selection.
From GenRule Require Environment.
From RankCut Require Names.
From RankExt Require Gate Inherit Law.
Import FirstOrder FunctionalSyntax ListNotations.
Module L:=HierarchyTest.Language.
Module H:=Hw.Syntax.
Fixpoint interpret {n}(v:nat->term n)(p:L.statement):formula n := match p with
| L.same x y=>equal(Uniform.Language.tm v x)(Uniform.Language.tm v y)
| L.entry x h y k=>Graphs.member(Uniform.Language.tm v x)(Uniform.Language.tm v h)(Uniform.Language.tm v y)(Uniform.Language.tm v k)
| L.accepts x h=>Gate.name(Uniform.Language.tm v x)(Uniform.Language.tm v h)
| L.good_name x=>Selector.good(Uniform.Language.tm v x)
| L.both x y=>conjunction(interpret v x)(interpret v y)
| L.either x y=>disjunction(interpret v x)(interpret v y)
| L.bot=>falsity | L.arrow x y=>implication(interpret v x)(interpret v y)
| L.all i x=>universal(interpret(Uniform.Language.up v i)x) end.
Definition sentence p : formula 0 :=interpret Uniform.Language.empty(L.translate 0 L.origin p).
Definition axiom (hier:bool):=if hier then Theories.hierarchy_formula(H.Var 0)(H.Var 1)
 else Theories.extensionality_formula(H.Var 0)(H.Var 1).
Definition claim hier:=H.All(H.All(axiom hier)).
Theorem arbitrary hier:derives [] (sentence(claim hier)).
Proof. destruct hier;[exact(Inherit.hierarchy 0 Uniform.Language.empty)|exact(Law.extensional 0 Uniform.Language.empty)]. Qed.
Definition mixed p:=Branch.choose (Virtual.stopped Stopped.law)
 (@Finite.assertion 0 (Registers.later(TableHierarchy.Language.sentence p))) (sentence p).
Theorem realized hier:derives [] (mixed(claim hier)).
Proof. apply conjunction_intro.
 - apply Finite.publish;intros n G b xs report.
   rewrite (Registers.formula_at _ n _ (SelectedModel.Certificate.table xs) (fun _=>eq_refl)).
   destruct hier;[exact(proj1(Selection.inherited G b xs report))|exact(proj1(proj2(Selection.inherited G b xs report)))].
 - apply implication_intro;apply weakening with(Γ:=[]);[apply arbitrary|intros A []].
Qed.
Definition lines hier:=[Hilbert.Line(axiom hier)(Hilbert.Ax
 (if hier then Theories.HV(H.Var 0)(H.Var 1) else Theories.HExt(H.Var 0)(H.Var 1)));
 Hilbert.Line(H.All(axiom hier))(Hilbert.Gen 0);Hilbert.Line(claim hier)(Hilbert.Gen 1)].
Theorem checked hier:Theories.check_proof Theories.TH(lines hier)(claim hier)=true /\
 ProofCode.check_code_for Theories.TH(claim hier)(ProofCode.encode_packet_code
 (ProofCode.Packet Theories.TH(claim hier)(lines hier)))=true /\ derives [] (mixed(claim hier)).
Proof. destruct hier;split;[reflexivity|split;[rewrite ProofCode.check_code_encode;reflexivity|apply realized]|
 reflexivity|split;[rewrite ProofCode.check_code_encode;reflexivity|apply realized]]. Qed.
Theorem push {n} G d(a h w:term n)(cl:derives G(Virtual.closed Stopped.law))
 (nm:derives G(Gate.name a h))(word:derives G(Environment.word Selection.law d w)):
 derives G(Environment.word Selection.law(S(S d))(Pair.cons h(Pair.cons a w))).
Proof. exact(Names.push _ d a h w cl(conjunction_left _ _ _ _ nm)word). Qed.
Print Assumptions checked.
Print Assumptions push.
