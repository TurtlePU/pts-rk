(** Shifting the product with its two literal zero ranks. All intermediate
    calls fit one receiver, independently of the depth of the source term. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require Import DegreeProgram Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require Import Untagged UntaggedNodes ShiftView.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticNumericConstructors ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rank0:=(TypingProgram.sort(nc 0)).
Local Abbreviation ranks:=(TypingProgram.ap rank0 rank0).
Inductive part:=number | rank | prefix2 | domain | whole (q:mode).
Definition request (p:part)(a:nat->term):=match p with
 |number=>invoke Natural[nc 0;Zero]
 |rank=>invoke Shift[a 0;rank0;rank0]
 |prefix2=>invoke Shift[a 0;ranks;ranks]
 |domain=>invoke Shift[a 0;TypingProgram.ap ranks(a 1);TypingProgram.ap ranks(a 3)]
 |whole q=>invoke Shift[a 0;Untagged.target(mode_shape q)(a 1)(a 2);Untagged.target(mode_shape q)(a 3)(a 4)] end.
Lemma request_sub p a:subst_term a(request p Var)=request p a.
Proof.
 destruct p as [| | | |q];try destruct q;
 unfold request,mode_shape,Untagged.target,form,TypingProgram.prod,TypingProgram.ap,TypingProgram.sort;
 rewrite ArithmeticCallSyntax.invoke_subst;cbn [map];repeat first[rewrite ArithmeticContextInsertionSyntax.binary_subst|
 rewrite ArithmeticTypedVariable.unary_subst];reflexivity.
Qed.
Lemma room G p a B U (small:Workspace.small G a B)(fits:derives G(Le(Workspace.price B)U)):
 derives G(Le(request p a)U).
Proof. rewrite <-request_sub;eapply transitive;[apply Workspace.pay;[destruct p;try destruct q;vm_compute;lia|exact small]|exact fits]. Qed.
Theorem joined G q B U P k l r l' r' (M:derives G(model U P(Succ U)))
 (small:Workspace.small G (fun i=>nth i[k;l;r;l';r']Zero)B)(fits:derives G(Le(Workspace.price B)U))
 (L:derives G(graph U P k l l'))(R:derives G(graph U P(next q k)r r')):
 derives G(graph U P k(Untagged.target(mode_shape q)l r)(Untagged.target(mode_shape q)l' r')).
Proof.
 pose(a:=fun i=>nth i[k;l;r;l';r']Zero).
 pose(pay:=fun p=>room G p a B U small fits).
 destruct q;[|exact(ArithmeticShiftConstructors.node _ LamNode _ _ _ _ _ _ _ M L R(pay(whole LamNode)))|
 exact(ArithmeticShiftConstructors.node _ AppNode _ _ _ _ _ _ _ M L R(pay(whole AppNode)))].
 pose(z:=ArithmeticNumericConstructors.zero G U P M (pay number)).
 pose(s:=ArithmeticShiftConstructors.copy G false U P k (nc 0) Zero M z (eq_reflexivity _ _) (pay rank)).
 pose(h:=ArithmeticShiftConstructors.node G AppNode U P k _ _ _ _ M s s (pay prefix2)).
 pose(d:=ArithmeticShiftConstructors.node G AppNode U P k _ _ _ _ M h L (pay domain)).
 exact(ArithmeticShiftConstructors.node G PiNode U P k _ _ _ _ M d R (pay(whole PiNode))).
Qed.
Print Assumptions joined.
