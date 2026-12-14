(** Write the selected variable clause at the full wire of the chosen proof.
    Scope and serializability of that wire come from its own typing and tag. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticSerializationBounds
 ArithmeticTypedSourceTreeViews ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticArgumentPruning.
From ManuscriptFullCutSyntax Require Bank Leaves.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags TagInductionRules Storage.
From ManuscriptShiftNodes Require Space Physical Node.
From ManuscriptShiftOlder Require Source.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation var := (unary TVar).

Lemma name G W H a ps t l (arity:length ps=1)
 (model:derives G (SubjectTags.model (Storage.ceiling W) H))
 (old:derives G (SubjectTags.row (Storage.ceiling W) H (Node.key SubjectTags.variable_case a ps) t l)) :
 derives G (Eq (var (a 4)) t).
Proof.
 eapply (Physical.open_tag G (Storage.ceiling W) H SubjectTags.variable_case a ps t l _ arity model old); intros J f mv v _ full _.
 cbn [rename_formula]; rewrite ArithmeticArgumentPruning.unary_rename. exact full.
Qed.

Lemma serialization G W Q :
 le G (ArithmeticSerializationBounds.limit (Source.width Q)) (Space.width W Q).
Proof.
 pose proof (Workspace.pay G (ArithmeticSerializationBounds.limit
   (ArithmeticScopeCarrier.scope_limit (Var 0))) (fun _=>Storage.ceiling Q)
   (Space.fields W Q) ltac:(vm_compute;lia) (fun _=>Space.target G W Q)) as paid.
 rewrite ArithmeticSerializationBounds.limit_subst,ArithmeticScopeCarrier.scope_limit_subst in paid.
 exact paid.
Qed.

Theorem code G W Q S H X P d D u A q m full marks (src:derives G(raw Q S))
 (tags:derives G(SubjectTags.model(Storage.ceiling Q)H))(dst:derives G(raw X P))
 (fee:le G(Space.width W Q)X)(tree:derives G(row Q S Tree[q;tj d D u A]))
 (depth:derives G(row Q S Natural[d;m]))(tag:derives G(TagPackets.ready_formula Q H q full marks)):
 derives G(row X P Code[full]).
Proof.
 eapply(OriginalPackets.at_model G(Source.width Q));intros J f R move _ local.
 rewrite Source.width_ren in local.
 pose proof(move _ src)as src';rewrite model_rename in src'.
 pose proof(move _ dst)as dst';rewrite model_rename in dst'.
 pose proof(move _ tags)as tags';rewrite TagInductionRules.model_ren in tags'.
 pose proof(move _ tree)as tree';rewrite fact_rename in tree';cbn[map]in tree';rewrite ArithmeticTypedSourceTreeViews.tj_rename in tree'.
 pose proof(move _ depth)as depth';rewrite fact_rename in depth';cbn[map]in depth'.
 pose proof(move _ tag)as tag';rewrite TagPackets.formula_ren in tag'.
 pose(sc:=and_left _ _ _(Source.scopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ src' tags' local
   (reflexive _ _) tree' depth' tag')).
 pose proof(move _ (transitive _ _ _ _ (serialization G W Q) fee))as bill.
 cbn[rename_formula]in bill;rewrite ArithmeticSerializationBounds.limit_rename,Source.width_ren in bill.
 rewrite fact_rename;exact(ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ local dst' bill sc).
Qed.

Theorem selected G W Q S H X P d D u A q m full marks k a t
 (src:derives G(raw Q S))(tags:derives G(SubjectTags.model(Storage.ceiling Q)H))
 (dst:derives G(raw X P))(fee:le G(Space.width W Q)X)
 (tree:derives G(row Q S Tree[q;tj d D u A]))(depth:derives G(row Q S Natural[d;m]))
 (tag:derives G(TagPackets.ready_formula Q H q full marks))(idx:derives G(row Q S Natural[a;k]))
 (old_fit:le G(var a)Q)(old_name:derives G(Eq(var a)t)):
 derives G(Bank.cut X P k full t full).
Proof.
 pose (kn:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 idx)(Space.numeric G W Q)).
 pose (fn:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 (and_left _ _ _ tag))(Space.target G W Q)).
 pose (bank:=Bank.Frame G(Space.fields W Q)X P k full dst fee kn fn
   (code _ W _ _ _ _ _ _ _ _ _ _ _ _ _ src tags dst fee tree depth tag)).
 pose (num:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ (Space.raw_room G W Q)fee)src dst idx).
 eapply Bank.endpoints;[exact old_name|apply eq_reflexivity|].
 exact(Leaves.selected G _ _ _ k full a k full bank (transitive _ _ _ _ old_fit(Space.numeric G W Q))
   num (eq_reflexivity _ _) (eq_reflexivity _ _)).
Qed.

Print Assumptions selected.
