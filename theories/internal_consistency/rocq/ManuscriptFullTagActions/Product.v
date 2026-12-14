(** Original checker actions on the full product written by the source tagger. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceAssignments Require ProductTags.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticShiftConstructors ArithmeticShiftTotality
 ArithmeticShiftEnvelopes ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticNaturalInjectivity
 ArithmeticCallArguments ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition literal (a:nat->term): SubjectTags.data SubjectTags.product_case a=prod(a 5)(a 6)(a 9)(a 11):=eq_refl.
Lemma address G B W k x y (cutoff:derives G(Le k B))(old:derives G(Le x B))(new:derives G(Le y B))
 (fee:derives G(Le(Workspace.price B)W)):derives G(Le(invoke Shift[k;x;y])W).
Proof.
 pose(env:=fun i=>nth i[k;x;y]Zero).
 pose proof(Workspace.pay G(invoke Shift[Var 0;Var 1;Var 2])env B ltac:(vm_compute;lia)
   ltac:(intros [|[|[|i]]];first[exact cutoff|exact old|exact new|destruct i;apply zero]))as bill.
 rewrite ArithmeticCallSyntax.invoke_subst in bill;exact(transitive _ _ _ _ bill fee).
Qed.
Section Receiver.
Context {G:list formula}{B W R k:term}(raw:derives G(model W R(Succ W)))(fee:derives G(Le(Workspace.price B)W))(cutoff:derives G(Le k B)).
Let sh x y:=row W R Shift[k;x;y].
Lemma sort_field a b i (src:derives G(row W R Natural[a;i]))(dst:derives G(row W R Natural[b;i]))
 (size:derives G(Le(sort a)B)):derives G(sh(sort a)(sort b)).
Proof.
 pose(eq:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ raw src dst).
 pose(stored:=ArithmeticShiftConstructors.copy G false W R k a i raw src(eq_reflexivity _ _)
  (address _ _ _ _ _ _ cutoff size size fee)).
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity| |exact stored].
 unfold sort,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eq].
Qed.
Theorem shift a b c d i j A F A' F'
 (ai:derives G(row W R Natural[a;i]))(ci:derives G(row W R Natural[c;i]))
 (bj:derives G(row W R Natural[b;j]))(dj:derives G(row W R Natural[d;j]))
 (domain:derives G(sh A A'))(family:derives G(row W R Shift[Succ k;F;F']))
 (old:derives G(Le(prod a b A F)B))(new:derives G(Le(prod c d A' F')B)):
 derives G(sh(prod a b A F)(prod c d A' F')).
Proof.
 pose(od:=fst(ProductTags.components G B TPi _ _ old)).
 pose(nd:=fst(ProductTags.components G B TPi _ _ new)).
 pose(og:=fst(ProductTags.components G B TApp _ _ od)).
 pose(ng:=fst(ProductTags.components G B TApp _ _ nd)).
 pose(pair:=ProductTags.components G B TApp _ _ og).
 pose(left:=sort_field _ _ _ ai ci(fst pair));pose(right:=sort_field _ _ _ bj dj(snd pair)).
 pose(grades:=ArithmeticShiftConstructors.node G AppNode W R k _ _ _ _ raw left right(address _ _ _ _ _ _ cutoff og ng fee)).
 pose(head:=ArithmeticShiftConstructors.node G AppNode W R k _ _ _ _ raw grades domain(address _ _ _ _ _ _ cutoff od nd fee)).
 exact(ArithmeticShiftConstructors.node G PiNode W R k _ _ _ _ raw head family(address _ _ _ _ _ _ cutoff old new fee)).
Qed.
End Receiver.
Definition substitute:=ProductTags.product.
(** The body continuation receives the actual shifted replacement and its
    output envelope. The source scope may describe an arbitrary term. *)
Theorem raised G S O W R n u Z (old:derives G(model S O(Succ S)))(dst:derives G(model W R(Succ W)))
 (room:derives G(Le(ArithmeticShiftEnvelopes.limit S)W))(scope:derives G(row S O Scope[n;u]))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall v,
  derives J(Le v(Exp(ArithmeticShiftEnvelopes.exponent(rename_term f n)(rename_term f u))))->
  derives J(row(rename_term f W)(rename_term f R)Shift[Zero;rename_term f u;v])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total G S O W R n Zero u old dst room(zero _ _)scope)|].
 unfold shift_formula;eapply(use _ Datatypes.S (ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0)).
 - match goal with |-derives (?A :: ?J) _ => pose proof(and_left _ _ _(here J A))as bound end.
   match type of bound with derives ?J _ => change(derives J (Le(Var 0)(Exp(rename_term Datatypes.S(ArithmeticShiftEnvelopes.exponent n u)))))in bound end.
   rewrite ArithmeticShiftEnvelopes.exponent_rename in bound;exact bound.
 - eapply and_right;eapply and_right;apply here.
Qed.
Print Assumptions shift.
Print Assumptions substitute.
Print Assumptions raised.
