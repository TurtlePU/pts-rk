(** The three judgment forms on the unchanged binder tape. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTypedSourceApplicationRules ArithmeticCallCongruence.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedFrame Require Frame Port.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches CutState.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Definition terms(w:env) t u A x y B:env:=fun i=>match i with
 |13=>t|14=>A|15=>u|16=>x|17=>B|18=>y|_=>w i end.
Local Ltac part:=first[apply reflexive|lazymatch goal with |-derives _ (Le _ (pair_term ?a ?b))=>
 first[eapply transitive with(t:=a);[part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
 eapply transitive with(t:=b);[part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]] end].
Lemma ej_fits G d D t u A Q (paid:derives G(Le(ej d D t u A)Q)):
 ((derives G(Le t Q)*derives G(Le u Q))*derives G(Le A Q))%type.
Proof. repeat split. all:eapply transitive;[|exact paid];unfold ej,unary;part. Qed.
Section Same.
Context {G:list formula}{mode:bool}{e v:env}{s c:term}{w:env}{tape d D m:term}.
Context (ready:derives G(CutState.ready Frame.rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (prefix:derives G(CutFrames.traces mode e w tape(v 6)))(room:forall i,i<13->derives G(Le(w i)(e 0)))
 (paid:derives G(Le tape(e 0)))(num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (depth:derives G(Eq d(w 0)))(base:derives G(Eq D(w 1))).
Theorem equality t u A x y B
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;ej d D t u A]))
 (out:derives G(Le(ej(w 2)(w 3)x y B)(e 0)))
 (l:derives G(image mode e w t x))(r:derives G(image mode e w u y))(ty:derives G(image mode e w A B)):
 CutBranches.port G Frame.rel mode e v c(ej d D t u A)(ej(w 2)(w 3)x y B).
Proof.
 pose(orig:=ej_fits _ _ _ _ _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 src)less)).
 pose(dst:=ej_fits _ _ _ _ _ _ _ out).
 eapply(Port.port _ _ _ _ _ _ _ _ _ ready setup same src less out paid).
 apply(Frame.request G mode e(terms w t u A x y B)tape _ _ _ m).
 - intros i hi;do 13(destruct i as [|i];[apply room;lia|]).
   destruct i as [|[|[|[|[|[|i]]]]]];try lia;first[exact(fst(fst orig))|exact(snd(fst orig))|exact(snd orig)|
    exact(fst(fst dst))|exact(snd(fst dst))|exact(snd dst)].
 - destruct mode;exact prefix.
 - apply or_right,or_right,and_intro;[apply ArithmeticTypedSourceApplicationRules.ej_equal;first[exact depth|exact base|apply eq_reflexivity]|].
   repeat first[exact l|exact r|exact ty|apply eq_reflexivity|apply and_intro].
 - exact num.
 - exact ctx.
Qed.
Theorem context (src:derives G(fact(e 2)(Succ(e 1))Tree[c;cj d D]))
 (out:derives G(Le(cj(w 2)(w 3))(e 0))):CutBranches.port G Frame.rel mode e v c(cj d D)(cj(w 2)(w 3)).
Proof.
 eapply(Port.port _ _ _ _ _ _ _ _ _ ready setup same src less out paid).
 apply(Frame.request G mode e(terms w Zero Zero Zero Zero Zero Zero)tape _ _ _ m).
 - intros i hi;do 13(destruct i as [|i];[apply room;lia|]);destruct i as [|[|[|[|[|[|i]]]]]];try lia;apply zero.
 - destruct mode;exact prefix.
 - apply or_left,and_intro;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;assumption]|apply eq_reflexivity].
 - exact num.
 - exact ctx.
Qed.
End Same.
Print Assumptions equality.
Print Assumptions context.
