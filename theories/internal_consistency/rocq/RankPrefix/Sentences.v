(** Four closed source sentences on a single interpretation. The stopping
    branch retains its original finite diagram and the membership graph is
    shared with the three preceding rank interpretations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From Uniform Require Language Selector.
From HierarchyTest Require Graphs Language.
From TableHierarchy Require Language.
From UniformLogic Require Branch.
From ClosedCut Require Stopped Finite.
From ModelChoice Require Virtual Selected.
From ModelPacking Require Registers.
From SelectedModel Require Certificate.
From ModelQuery Require World.
From Algebraic Require Selection Domain Lines Complete.
From RankSep Require Preserve Sentences.
From RankMeet Require Source.
From RankPrefix Require Bank Publication.
Import FirstOrder FunctionalSyntax ListNotations.
Module L:=HierarchyTest.Language.
Fixpoint read_named menu {n}(v:nat->term n)(p:L.statement):formula n := match p with
| L.same x y=>equal(Uniform.Language.tm v x)(Uniform.Language.tm v y)
| L.entry x h y k=>Graphs.member(Uniform.Language.tm v x)(Uniform.Language.tm v h)(Uniform.Language.tm v y)(Uniform.Language.tm v k)
| L.accepts x h=>Bank.name menu(Uniform.Language.tm v x)(Uniform.Language.tm v h)
| L.good_name x=>Selector.good(Uniform.Language.tm v x)
| L.both x y=>conjunction(read_named menu v x)(read_named menu v y)
| L.either x y=>disjunction(read_named menu v x)(read_named menu v y)
| L.bot=>falsity | L.arrow x y=>implication(read_named menu v x)(read_named menu v y)
| L.all i x=>universal(read_named menu(Uniform.Language.up v i)x) end.
Definition interpret {n}:= @read_named Bank.palette n.
Definition sentence p : formula 0 :=interpret Uniform.Language.empty(L.translate 0 L.origin p).
Definition mixed p:=Branch.choose (Virtual.stopped Stopped.law)
 (@Finite.assertion 0 (Registers.later(TableHierarchy.Language.sentence p))) (sentence p).
Theorem intersection : derives [] (sentence RankMeet.Source.claim).
Proof. exact(Publication.intersection 0 Uniform.Language.empty). Qed.
Theorem singleton : derives [] (sentence SeparationTest.Source.claim).
Proof. exact(Publication.singleton 0 Uniform.Language.empty). Qed.
Theorem previous hier:derives [] (sentence(RankExt.Sentences.claim hier)).
Proof. destruct hier;[exact(Preserve.hierarchy _ Publication.closure 0 Uniform.Language.empty)|
 exact(Preserve.extensional _ Publication.closure 0 Uniform.Language.empty)]. Qed.
Lemma from_lines cert p(ok:Theories.check_proof Theories.THFinite cert p=true)(here:derives [](sentence p)):
 derives [](mixed p).
Proof. apply conjunction_intro;[|apply implication_intro;apply weakening with(Γ:=[]);[exact here|intros F []]].
 apply Finite.publish;intros n G b xs report.
 rewrite(Registers.formula_at _ n _ (Certificate.table xs)(fun _=>eq_refl)).
 pose(w:=Algebraic.Domain.world G xs).
 pose(pr:=Lines.replay (Theories.axiom_formula Theories.THFinite) w cert p
   (fun t q used ax=>Complete.axioms n G b xs report t q ax) ok).
 apply(pr w (World.id w)(Certificate.table xs)80(fun _=>0));[repeat split;reflexivity|lia|].
 intro i;exact(Algebraic.Domain.default G b xs report 0).
Qed.
Theorem joint:derives [](conjunction(mixed RankMeet.Source.claim)(conjunction(mixed SeparationTest.Source.claim)
 (conjunction(mixed(RankExt.Sentences.claim false))(mixed(RankExt.Sentences.claim true))))).
Proof. apply conjunction_intro;[apply(from_lines RankMeet.Source.lines);[reflexivity|exact intersection]|].
 apply conjunction_intro;[apply(from_lines SeparationTest.Source.lines);[reflexivity|exact singleton]|].
 apply conjunction_intro;[apply(from_lines(RankExt.Sentences.lines false));[reflexivity|apply previous]|
 apply(from_lines(RankExt.Sentences.lines true));[reflexivity|apply previous]]. Qed.
Print Assumptions intersection.
Print Assumptions joint.
