(** Install the five degree-cap rules on the full and label wires produced
    by the physical source tagger. Conversion forwards slot zero. *)
From ManuscriptArithmeticElaboration Require Export PassScopeStep FieldSelection.
From ManuscriptDegreeDescent Require CapPrices DegreeCaps.
From ManuscriptObservationCost Require CostProgram.
From ManuscriptArithmeticPass Require GradeDispatch Workspace.
From ManuscriptArithmeticDecoration Require Import SubjectTags TagPackets RuleStorage Storage.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation cap:=DegreeCaps.cap.
Local Abbreviation num W S x y:=(fact S(Succ W)Natural[x;y]).
Local Abbreviation mx W S i j r:=(fact S(Succ W)Maximum[Succ i;j;r]).
Definition previous G V D C k (a:nat->term):Type:=match k with
 | sort_case|variable_case|product_case=>unit
 | lambda_case=>derives G(cap V D (a 13)(a 14) C C)
 | application_case=>(derives G(cap V D (a 9)(a 10) C C)*derives G(cap V D (a 11)(a 12) C C))%type
 | conversion_case=>derives G(cap V D (a 9)(a 10) C C) end.
Local Abbreviation both W H c s h:=(TagPackets.ready_formula W H c s h).
Definition regs (xs:list term) i:=nth i xs Zero.
Lemma wire G Q H c x h (ready:derives G(both Q H c x h)):
 derives G(And(Le x(ceiling Q))(Le h(ceiling Q))).
Proof. pose(row:=and_left _ _ _ ready);apply and_intro;apply ArithmeticDiscreteOrder.reflects;
 first[exact(field_bound _ _ _ _ _ 1 row)|exact(field_bound _ _ _ _ _ 2 row)]. Qed.
Definition inputs k (a:nat->term) C i j r:= match k with
 | sort_case|variable_case=>[C;C;a 3]
 | product_case=>[C;C;binary TApp(SubjectTags.grades(a 5)(a 6))(a 9);a 11]
 | lambda_case=>[C;C;a 11;a 13;a 6;a 7;a 14;C;i;j;r]
 | application_case=>[C;C;a 9;a 11;a 10;a 12;C]
 | conversion_case=>[] end.
Definition instruction k:= match k with sort_case=>DegreeCaps.sort_node|variable_case=>DegreeCaps.var_node|
 product_case=>DegreeCaps.product_node|lambda_case=>DegreeCaps.lambda_node|_=>DegreeCaps.app_node end.
Definition decoded G W S k (a:nat->term) i j r :Type:= match k with
 |lambda_case=>(derives G(num W S(a 6)i)*derives G(num W S(a 7)j)*derives G(mx W S i j r))%type
 |_=>unit end.
Local Ltac part h:=first [exact h|lazymatch type of h with |derives ?G(Le(pair_term ?x ?y)?b)=>
 first[let p:=constr:(transitive G x _ b (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.left_bound G x y)) h)in part p|
 let p:=constr:(transitive G y _ b (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G x y)) h)in part p]end].
Theorem from_ready G Q H W S V D C k a i j r (table:derives G(DegreeCaps.table V W S D))
 (space:derives G(Le(Workspace.price(ceiling Q))V)) (top:derives G(Le C(ceiling Q)))
 (ready:derives G(both Q H(node k a)(data k a)(marks k a)))
 (kids:previous G V D C k a)(numbers:decoded G W S k a i j r)
 (ranks:match k with lambda_case=>(derives G(Le i C)*derives G(Le j C)*derives G(Le r C))%type|_=>unit end):
 derives G(cap V D(data k a)(marks k a) C C).
Proof.
 destruct k;try solve[exact kids].
 all:pose(wires:=wire _ _ _ _ _ _ ready);pose(subject:=and_left _ _ _ wires);pose(label:=and_right _ _ _ wires);
 cbv beta iota zeta delta [marks data SubjectTags.grades unary binary] in subject,label.
 all:lazymatch goal with |- derives _ (cap _ _ (data ?k _) _ _ _) =>
 eapply (CapPrices.funded G V W S D (instruction k)(regs(inputs k a C i j r))(ceiling Q) table);[|exact space| | |] end.
 all:try exact tt;try apply eq_reflexivity.
 all:cbn[DegreeCaps.subtrees DegreeCaps.grades DegreeCaps.test CostProgram.facts instruction] in *.
 all:try solve[repeat split;first[exact kids|exact(fst kids)|exact(snd kids)|exact(fst(fst numbers))|exact(snd(fst numbers))|exact(snd numbers)|exact tt]].
 all:try solve[exact(snd ranks)].
 all:intros q;unfold regs,inputs;repeat (destruct q as [|q];[cbn[nth];first[exact top|part subject|part label|
 apply(transitive _ _ C _);[first[exact(fst(fst ranks))|exact(snd(fst ranks))|exact(snd ranks)]|exact top]]|]);
 destruct q;apply zero.
Qed.
Print Assumptions from_ready.

Theorem from_children G Q H W S V D C n k a i j
 (models:derives G(PassScopeStep.resources Q H W S))
 (table:derives G(DegreeCaps.table V W S D))(space:derives G(Le(Workspace.price(ceiling Q))V))
 (raw_space:derives G(Le(Workspace.price Q)W))(top:derives G(Le C Q))
 (root:derives G(Le(node k a)C))(depth:derives G(Le n(ceiling Q)))
 (P:RuleStorage.previous G Q H k a)(N:PassScopes.numbers G W S n k a i j)
 (scopes:PassScopes.child_scopes G W S n k a)(caps:previous G V D C k a):
 derives G(And(PassScopePacket.fields Q H W S n(node k a)(data k a)(marks k a))
              (cap V D(data k a)(marks k a)C C)).
Proof.
 pose(raw:=and_left _ _ _ (and_right _ _ _ models)).
 pose(prev:=PassScopes.from_children G Q H W S n k a i j (and_left _ _ _ models)
 (transitive _ _ _ _ root top) P raw (and_right _ _ _ (and_right _ _ _ models)) depth N scopes).
 apply and_intro;[exact prev|]. pose(ready:=and_left _ _ _ prev).
 pose(budget:=transitive _ _ _ _ top (PassScopeStep.floor G Q)).
 destruct k.
 all:try solve [eapply (from_ready _ _ _ _ _ _ _ _ _ _ Zero Zero Zero table space budget ready caps tt tt)].
 destruct N as [one two].
 assert(first:derives G(Le(Succ i)C)) by
 (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(OriginalRowRanks.number _ _ _ _ _ raw one)|];
 eapply transitive;[exact(FieldSelection.strict_parameter _ lambda_case a 5 ltac:(cbn;lia))|exact root]).
 assert(second:derives G(Le j C)) by
 (eapply transitive;[exact(OriginalRowRanks.number _ _ _ _ _ raw two)|];
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(FieldSelection.strict_parameter _ lambda_case a 6 ltac:(cbn;lia))|exact root]).
 eapply GradeDispatch.either;[exact(ArithmeticDiscreteOrder.compare G (Succ i) j)| |];
 intros J mv cmp.
 - pose(q:=GradeDispatch.upper_max J W S Q (Succ i) j true (mv _ raw)(mv _ raw_space)
 (mv _ (transitive _ _ _ _ first top))(mv _ (transitive _ _ _ _ second top))cmp).
   apply(from_ready J Q H W S V D C lambda_case a i j j (mv _ table)(mv _ space)(mv _ budget)(mv _ ready)(mv _ caps)
   (mv _ one,mv _ two,q)(mv _ (ArithmeticCallBounds.forget_successor _ _ _ first),mv _ second,mv _ second)).
 - pose(q:=GradeDispatch.upper_max J W S Q (Succ i) j false (mv _ raw)(mv _ raw_space)
 (mv _ (transitive _ _ _ _ first top))(mv _ (transitive _ _ _ _ second top))(ArithmeticCallBounds.forget_successor _ _ _ cmp)).
   apply(from_ready J Q H W S V D C lambda_case a i j (Succ i) (mv _ table)(mv _ space)(mv _ budget)(mv _ ready)(mv _ caps)
   (mv _ one,mv _ two,q)(mv _ (ArithmeticCallBounds.forget_successor _ _ _ first),mv _ second,mv _ first)).
Qed.
Print Assumptions from_children.
