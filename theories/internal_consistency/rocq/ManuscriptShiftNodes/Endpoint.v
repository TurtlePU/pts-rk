(** Two independently supplied tag rows on the actual replay nodes. The
    projection theorem identifies their full fields by tagger functionality. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticBinaryConstructors.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptShiftNodes Require Node Space Edges Guards.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors SubjectTags.
Local Abbreviation raw W R:=(ArithmeticCheckerFacts.model W R(Succ W)).
Local Abbreviation tagger W H:=(SubjectTags.model(Storage.ceiling W)H).
Local Abbreviation tag W H c t m:=(SubjectTags.row(Storage.ceiling W)H c t m).
Local Abbreviation tree W R k a ps:=(fact R(Succ W)Tree[Node.key k a ps;RuleGraph.label(TaggedReplay.instruction k)a]).
Definition retained G op (a b:env):Type:=match op with
 |product_case=>Edges.ranks G product_case a b|_=>unit end.
Definition inputs G X K k d op (a b l r:env):Type:=match op with
 |sort_case=>derives G(Edges.edge X K k d(unary TSort(a 4))(unary TSort(b 4)))
 |_=>Edges.children G X K k d op a b l r end.
Definition result W H Q F X K k d op a b ps qs l r:=
 And(Node.fields W H op a ps l)(And(Node.fields Q F op b qs r)
 (Edges.edge X K k d(Node.full op a l)(Node.full op b r))).
Lemma combine G W H Q F S X K k d op a b ps qs l r
 (M:Edges.table G W Q S X K k d)(ns:Edges.numbers G Q S op a)(rs:retained G op a b)
 (ih:inputs G X K k d op a b l r)
 (src:derives G(Node.fields W H op a ps l))(dst:derives G(Node.fields Q F op b qs r)):
 derives G(result W H Q F X K k d op a b ps qs l r).
Proof.
 pose(lo:=transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1(and_left _ _ _ src))(Space.original _ W Q)).
 pose(hi:=transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1(and_left _ _ _ dst))(Space.target _ W Q)).
 apply(and_intro _ _ _ src);apply(and_intro _ _ _ dst).
 destruct op.
 - exact ih.
 - exact ih.
 - exact(Edges.full G W Q S X K k d product_case a b l r M lo hi ns rs ih).
 - exact(Edges.join G W Q S X K k d LamNode _ _ _ _ M lo hi(fst ih)(snd ih)).
 - exact(Edges.join G W Q S X K k d AppNode _ _ _ _ M lo hi(fst ih)(snd ih)).
 - exact ih.
Qed.
Theorem at_node G W R H Q S F X K k d op a b ps qs l r
 (M:Edges.table G W Q S X K k d)(old:derives G(raw W R))(new:derives G(raw Q S))(inc:derives G(Le W Q))
 (tags:derives G(tagger W H))(labels:derives G(tagger Q F))(pcount:length ps=kids op)(qcount:length qs=kids op)
 (source:derives G(tree W R op a ps))(target:derives G(tree Q S op b qs))
 (guard:derives G(RuleGraph.guard W R(TaggedReplay.instruction op)a))(ranks:retained G op a b)
 (left:Node.prior G W H op ps l)(right:Node.prior G Q F op qs r)(calls:inputs G X K k d op a b l r):
 derives G(result W H Q F X K k d op a b ps qs l r).
Proof.
 exact(combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(Guards.numbers _ _ _ _ _ _ _ old new inc guard)ranks calls
 (Node.seal _ _ _ _ _ _ _ _ pcount tags source left)(Node.seal _ _ _ _ _ _ _ _ qcount labels target right)).
Qed.
Theorem identify G W H Q F X K k d op a b ps qs l r t m u n
 (tags:derives G(tagger W H))(labels:derives G(tagger Q F))(left:derives G(tag W H(Node.key op a ps)t m))
 (right:derives G(tag Q F(Node.key op b qs)u n))(built:derives G(result W H Q F X K k d op a b ps qs l r)):
 derives G(Edges.edge X K k d t u).
Proof.
 pose(s:=and_left _ _ _(and_left _ _ _ built));pose(q:=and_left _ _ _(and_left _ _ _(and_right _ _ _ built))).
 pose(le:=TaggerFunction.unique _ _ _ _ _ _ _ _ tags s left).
 pose(re:=TaggerFunction.unique _ _ _ _ _ _ _ _ labels q right).
 exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
 (eq_reflexivity _ _)(eq_reflexivity _ _)(and_left _ _ _ le)(and_left _ _ _ re)(and_right _ _ _(and_right _ _ _ built))).
Qed.
Print Assumptions at_node.
Print Assumptions identify.
