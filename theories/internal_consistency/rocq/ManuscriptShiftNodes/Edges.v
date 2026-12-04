(** Write an offset for annotated subjects in a fixed graph over the original
    checker. The storage proof uses the paid physical tagger outputs. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftConstructors ArithmeticOffsetShiftProgram ArithmeticCallBounds
 ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticCallArguments ArithmeticModelCarrier ArithmeticNumericConstructors
 ArithmeticStructuralCallBounds ArithmeticOrderDeductions.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptShiftNodes Require Node Space.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors SubjectTags.
Local Abbreviation num W R a i:=(fact R(Succ W)Natural[a;i]).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Definition edge X K:=ArithmeticOffsetShiftProgram.fact K(Succ X).
Definition graph Q S X K:=ArithmeticOffsetShiftProgram.model X S(Succ Q)K(Succ X).
Record table G W Q S X K k d:Type:=Table {
 offset:derives G(graph Q S X K); room:le G(Space.width W Q)X;
 cutoff:le G k Q; amount:le G d Q
}.
Arguments offset {_ _ _ _ _ _ _ _} _.
Arguments room {_ _ _ _ _ _ _ _} _.
Arguments cutoff {_ _ _ _ _ _ _ _} _.
Arguments amount {_ _ _ _ _ _ _ _} _.

Lemma join G W Q S X K k d b s t u v (M:table G W Q S X K k d)
 (old:le G(binary(tag b)s t)(Space.fields W Q))(new:le G(binary(tag b)u v)(Space.fields W Q))
 (left:derives G(edge X K k d s u))(right:derives G(edge X K(next b k)d t v)):
 derives G(edge X K k d(binary(tag b)s t)(binary(tag b)u v)).
Proof. exact(ArithmeticOffsetShiftConstructors.node G b X S(Succ Q)K k d s t u v(offset M)left right
 (transitive _ _ _ _ (Space.address _ _ _ _ _ _ _ (cutoff M)(amount M)old new)(room M))). Qed.

Lemma sort G W Q S X K k d a b i (M:table G W Q S X K k d)(size:le G(U a)(Space.fields W Q))
 (number:derives G(num Q S a i))(same:derives G(Eq a b)):derives G(edge X K k d(U a)(U b)).
Proof.
 pose(head:=ArithmeticOffsetShiftConstructors.copy G false Q X S K k d a i(offset M)
  (transitive _ _ _ _ (Space.raw_room _ _ _)(room M))number(eq_reflexivity _ _)
  (transitive _ _ _ _ (Space.address _ _ _ _ _ _ _ (cutoff M)(amount M)size size)(room M))).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same]|exact head].
Qed.
Definition ranks G op (a b:env):Type:=match op with
 |sort_case=>derives G(Eq(a 4)(b 4))
 |product_case=>(derives G(Eq(a 6)(b 6))*derives G(Eq(a 7)(b 7)))%type
 |lambda_case=>(derives G(Eq(a 7)(b 7))*derives G(Eq(a 8)(b 8)))%type
 |_=>unit end.
Definition numbers G Q S op (a:env):Type:=match op with
 |sort_case=>derives G(num Q S(a 4)(a 5))
 |product_case=>(derives G(num Q S(a 6)(a 8))*derives G(num Q S(a 7)(a 9)))%type
 |lambda_case=>(derives G(num Q S(a 7)(a 9))*derives G(num Q S(a 8)(a 10)))%type
 |_=>unit end.
Definition children G X K k d op (a b l r:env):Type:=match op with
 |sort_case=>unit
 |variable_case=>derives G(edge X K k d(unary TVar(a 4))(unary TVar(b 4)))
 |product_case|lambda_case=>(derives G(edge X K k d(l 0)(r 0))*derives G(edge X K(Succ k)d(l 2)(r 2)))%type
 |application_case=>(derives G(edge X K k d(l 0)(r 0))*derives G(edge X K k d(l 2)(r 2)))%type
 |conversion_case=>derives G(edge X K k d(l 0)(r 0)) end.

Local Ltac part h:=first[exact h|lazymatch type of h with derives ?G(Le(binary ?t ?a ?b)?z)=>
 first[let l:=constr:(transitive G a _ z(ArithmeticCallBounds.forget_successor _ _ _(first_bound G t a b))h)in part l|
 let r:=constr:(transitive G b _ z(ArithmeticCallBounds.forget_successor _ _ _(second_bound G t a b))h)in part r]end].
Lemma grades G W Q S X K k d a b c e i j (M:table G W Q S X K k d)
 (old:le G(SubjectTags.grades a b)(Space.fields W Q))(new:le G(SubjectTags.grades c e)(Space.fields W Q))
 (na:derives G(num Q S a i))(nb:derives G(num Q S b j))(ac:derives G(Eq a c))(be:derives G(Eq b e)):
 derives G(edge X K k d(SubjectTags.grades a b)(SubjectTags.grades c e)).
Proof.
 unfold SubjectTags.grades in old,new|-*;apply(join _ _ _ _ _ _ _ _ AppNode _ _ _ _ M old new).
 - exact(sort G W Q S X K k d a c i M ltac:(part old)na ac).
 - exact(sort G W Q S X K k d b e j M ltac:(part old)nb be).
Qed.
Theorem full G W Q S X K k d op a b l r(M:table G W Q S X K k d)
 (old:le G(Node.full op a l)(Space.fields W Q))(new:le G(Node.full op b r)(Space.fields W Q))
 (ns:numbers G Q S op a)(rs:ranks G op a b)(ih:children G X K k d op a b l r):
 derives G(edge X K k d(Node.full op a l)(Node.full op b r)).
Proof.
 destruct op;cbn [Node.full TaggedReplay.full]in old,new|-*.
 - exact(sort _ _ _ _ _ _ _ _ _ _ _ M old ns rs).
 - exact ih.
 - apply(join _ _ _ _ _ _ _ _ PiNode _ _ _ _ M old new);[|exact(snd ih)].
   apply(join _ _ _ _ _ _ _ _ AppNode (SubjectTags.grades(a 6)(a 7))(l 0)(SubjectTags.grades(b 6)(b 7))(r 0) M ltac:(part old)ltac:(part new));[|exact(fst ih)].
   exact(grades G W Q S X K k d (a 6)(a 7)(b 6)(b 7)(a 8)(a 9) M ltac:(part old)ltac:(part new)(fst ns)(snd ns)(fst rs)(snd rs)).
 - exact(join _ _ _ _ _ _ _ _ LamNode _ _ _ _ M old new(fst ih)(snd ih)).
 - exact(join _ _ _ _ _ _ _ _ AppNode _ _ _ _ M old new(fst ih)(snd ih)).
 - exact ih.
Qed.
Print Assumptions full.
