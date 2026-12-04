(** Reinstall all five original Code clauses at one width. Erased children
    absent from a parent output are charged to their own full input. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticShiftPolynomial
 ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSuccessorDeductions
 ArithmeticNumericFiniteModel ArithmeticPairSquaring.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptUntaggedErasure Require ErasureStorage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows ErasureFunctionViews.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeDepth Require DepthCalls DepthInstall.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureLifting Require Export Frame Charges.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition children G e s (x:env):=forall j n t y,nth_error(recursive_rows(rule s)x)j=Some(Code,[n;t;y])->derives G(answer e n t y).
Definition inputs G e s (x:env):=TypingViews.premises G(e 3)(Succ(e 2))(original(rule s)x).
Lemma price G e s x (F:derives G(frame e))(C:children G e s x)(O:inputs G e s x):
 derives G(Storage.paid(full s x)(ErasureFunctionViews.raw s x)).
Proof.
 assert(M:derives G(model(e 2)(e 3)(Succ(e 2))))by frame_field F.
 destruct s.
 - exact(ErasureStorage.sort_paid _ _ _ _ (Numbers.value _ _ _ _ _ M(O 0 _ _ eq_refl))(Numbers.envelope _ _ _ _ _ M(O 1 _ _ eq_refl))).
 - apply Storage.raw,reflexive.
 - eapply(Charges.product G(x 1)(x 2)(x 3)(x 4)(x 7)(x 8)(x 9)(x 10)(x 11)(x 12)).
   + exact(and_right _ _ _(C 0 _ _ _ eq_refl)).
   + exact(and_right _ _ _(C 1 _ _ _ eq_refl)).
   + exact(Charges.tag_code _ _ _ _ (Numbers.value _ _ _ _ _ M(O 0 _ _ eq_refl))(Numbers.envelope _ _ _ _ _ M(O 2 _ _ eq_refl))).
   + exact(Charges.tag_code _ _ _ _ (Numbers.value _ _ _ _ _ M(O 1 _ _ eq_refl))(Numbers.envelope _ _ _ _ _ M(O 3 _ _ eq_refl))).
   + exact(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ M(O 4 _ _ eq_refl)).
   + exact(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ M(O 5 _ _ eq_refl)).
 - exact(ErasureStorage.lam_paid _ _ _ _ (and_right _ _ _(C 1 _ _ _ eq_refl))).
 - exact(ErasureStorage.app_paid _ _ _ _ _ (and_right _ _ _(C 0 _ _ _ eq_refl))(and_right _ _ _(C 1 _ _ _ eq_refl))).
Qed.
Local Ltac subfield b:=
 first[exact b|lazymatch type of b with
 | derives ?G (Le (binary ?tag ?x ?y) ?D)=>first[
 let l:=constr:(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(DepthCalls.bin_left G tag x y))b)in subfield l|
 let r:=constr:(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(DepthCalls.bin_right G tag x y))b)in subfield r]
 | derives ?G (Le (unary ?tag ?x) ?D)=>
 let v:=constr:(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom tag)x))b)in subfield v
 end].
Lemma registers G e s x (F:derives G(frame e))(B:inside G e(x 0)(full s x))(C:children G e s x)(O:inputs G e s x):
 forall i,i<arity(rule s)->derives G(Le(x i)(ceiling(e 4))).
Proof.
 pose(t:=subject _ _ _ _ B);pose(n:=input_bound _ _ _ (depth _ _ _ _ B)).
 pose proof(input_bound _ _ _ t)as fb;pose proof(paid_bound _ _ _ _ t(price _ _ _ _ F C O))as eb.
 assert(cchild:forall j n u v,nth_error(recursive_rows(rule s)x)j=Some(Code,[n;u;v])->derives G(Le u(e 4))->derives G(Le v(ceiling(e 4))))
 by(intros j d u v h lim;exact(paid_bound _ _ _ _ lim(and_right _ _ _(C j _ _ _ h)))).
 assert(val:forall j c v,nth_error(original(rule s)x)j=Some(Natural,[c;v])->derives G(Le c(ceiling(e 4)))->derives G(Le v(ceiling(e 4))))
 by(intros j c v h small;eapply transitive;[eapply Numbers.value;[frame_field F|exact(O j _ _ h)]|exact small]).
 pose proof(t)as full0.
 destruct s;cbn [full ErasureFunctionViews.raw rule head_row snd er nth] in fb,eb,full0;
 unfold prod,pi_code,universe,TypingProgram.tuple,ap,lam,sort,var,dummy in fb,eb,full0;
 intros i h;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]];
 first[exact n|subfield fb|subfield eb|solve[apply(val 0 _ _ eq_refl);subfield fb]|
 solve[apply(val 1 _ _ eq_refl);subfield fb]|solve[apply(cchild 0 _ _ _ eq_refl);subfield full0]|
 solve[apply(cchild 1 _ _ _ eq_refl);subfield full0]|cbv in h;lia].
Qed.
Lemma raw_rows G e s x (F:derives G(frame e))
 (b:forall i,i<arity(rule s)->derives G(Le(x i)(ceiling(e 4))))(O:inputs G e s x):
 derives G(EquationRows.rows(e 6)(Succ(e 5))(original(rule s)x)).
Proof.
 assert(src:derives G(model(e 2)(e 3)(Succ(e 2))))by frame_field F.
 assert(dst:derives G(model(e 5)(e 6)(Succ(e 5))))by frame_field F.
 assert(room:derives G(Le(Workspace.price(ceiling(e 4)))(e 5)))by frame_field F.
 destruct s;repeat first[apply DepthInstall.rows_cons|solve[apply eq_reflexivity]|
 solve[eapply(Rebase.natural _ _ _ _ _ _ _ _ src dst room);[apply b;cbv;lia|first[exact(O 0 _ _ eq_refl)|exact(O 1 _ _ eq_refl)|exact(O 2 _ _ eq_refl)|exact(O 3 _ _ eq_refl)]]]].
 - eapply(Rebase.shift _ _ _ _ _ _ _ _ _ src dst room);[apply zero|apply b;cbv;lia|apply b;cbv;lia|exact(O 4 _ _ eq_refl)].
 - eapply(Rebase.family _ _ _ _ _ _ _ _ src dst room);[apply b;cbv;lia|apply b;cbv;lia|exact(O 5 _ _ eq_refl)].
Qed.
Lemma six_rows G e s x(C:children G e s x):derives G(EquationRows.rows(e 8)(Succ(e 7))(recursive_rows(rule s)x)).
Proof. destruct s;repeat first[apply DepthInstall.rows_cons|solve[apply eq_reflexivity]|
 exact(and_left _ _ _(C 0 _ _ _ eq_refl))|exact(and_left _ _ _(C 1 _ _ _ eq_refl))]. Qed.
Lemma write G e s x (F:derives G(frame e))(B:inside G e(x 0)(full s x))(C:children G e s x)(O:inputs G e s x)
 (guard:derives G(condition(rule s)x)):derives G(answer e(x 0)(full s x)(ErasureFunctionViews.raw s x)).
Proof.
 pose(p:=price _ _ _ _ F C O);pose(b:=registers _ _ _ _ F B C O).
 pose(D:=ceiling(e 4));assert(room:derives G(Le(Workspace.price D)(e 7)))by frame_field F.
 pose(v:=fun i=>nth i[x 0;full s x;ErasureFunctionViews.raw s x]Zero).
 assert(sm:Workspace.small G v D).
 { intros [|[|[|j]]];[apply input_bound;exact(depth _ _ _ _ B)|apply input_bound;exact(subject _ _ _ _ B)|
 exact(paid_bound _ _ _ _(subject _ _ _ _ B)p)|destruct j;apply zero]. }
 pose proof(Workspace.pay G(invoke Code[Var 0;Var 1;Var 2])v D ltac:(vm_compute;lia)sm)as h;
 rewrite ArithmeticCallSyntax.invoke_subst in h.
 assert(addr:derives G(Le(EquationProgram.request(head_row(rule s)x))(e 7)))by(destruct s;exact(transitive _ _ _ _ h room)).
 pose(w:=TypingRows.install G(e 7)(e 6)(Succ(e 5))(e 8)(rule s)x ltac:(frame_field F)
 (fun i lt=>transitive _ _ _ _ (b i lt)(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G D)room))
 (six_rows _ _ _ _ C)(raw_rows _ _ _ _ F b O)guard addr).
 apply and_intro;[destruct s;exact w|exact p].
Qed.
Print Assumptions write.
