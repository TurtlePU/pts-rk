(** The fixed validator uses names 80 and above. Once both source parameters
    are bound, the R formula is independent of the starting fresh name. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Syntax Theories.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language Certificates.
From UniformTarget Require Cut.
From TableHierarchy Require Check Language Endpoint.
From ModelData Require Extensional.
From ModelQuery Require Import World.
From Algebraic Require Lines.
From TermInstances Require Tags.
Import FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax. Module T:=Hw.Theories. Module L:=TableHierarchy.Language. Module Q:=TableHierarchy.Check.

Local Ltac syntax_norm :=
 cbv beta iota zeta delta [Tags.closed Tags.base Tags.law L.sentence L.interpret L.read_term L.push
 T.hierarchy_formula T.extensionality_formula T.mem T.vh T.subset H.Iff H.And H.Ex H.ren_term
 Q.expand Q.no Q.obj Q.top Q.mem Q.vh Q.field Certificates.row Certificates.factor Certificates.index
 within witness fm tm Uniform.Language.up set];
 repeat match goal with
 | |- context[Nat.eqb ?i ?j] =>
   first [rewrite (proj2(Nat.eqb_eq i j) ltac:(lia))|rewrite (proj2(Nat.eqb_neq i j) ltac:(lia))]
 end.

Lemma names {n} k (s t:nat->term n) f env
 (a:s 0=t 0)(b:s 1=t 1)(c:s 2=t 2)(d:s 3=t 3):
 fm s(Q.expand(L.interpret(Tags.closed k) f env))=fm t(L.sentence(Tags.closed k)).
Proof. destruct k;syntax_norm;now rewrite a,b,c,?d. Qed.

Theorem from_table w k (t:nat->term(dim w))
 (frame:Lines.frame w t)(geometry:proves w(fm t Q.validator))
 (ext:if k:bool then True else proves w(fm t Extensional.validator)):
 Lines.valid w(Tags.closed k).
Proof.
 assert(closed:proves w(fm t(L.sentence(Tags.closed k)))).
 { destruct k;[exact(Endpoint.from_checked _ t geometry)|exact(Extensional.from_checked _ t geometry ext)]. }
 intros j g s f env incoming fresh admitted.
 pose(t':=fun i=>trename(ren g)(t i)).
 pose proof(transport g _ closed)as proof;erewrite Cut.template_ren in proof;[|intro i;exact(eq_refl:t' i=t' i)].
 destruct frame as [a[b[c d]]],incoming as [a'[b'[c' d']]].
 unfold OrdinalTable.Binders.read;rewrite(names k s t' f env);[exact proof|..];
 unfold t';rewrite ?a,?b,?c,?d,World.fields;assumption.
Qed.
Print Assumptions names.
Print Assumptions from_table.
