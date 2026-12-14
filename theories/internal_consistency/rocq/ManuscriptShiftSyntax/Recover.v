(** Recover the same offset output in a fixed graph priced solely from
    the scoped source. The external mixed graph may be arbitrarily large. *)
From Stdlib Require Import List.
From ManuscriptCutOffset Require Mixed.
From ManuscriptArithmeticElaboration Require Allocation.
From SourceInduction Require OriginalPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticOffsetShiftProgram ArithmeticOffsetScopeOperations ArithmeticOffsetShiftTotality ArithmeticOffsetShiftEnvelopes
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetScope ArithmeticOffsetShiftBridge ArithmeticCallArguments
 ArithmeticInterchangeCarrier ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation graph X W R K:=(ArithmeticOffsetShiftProgram.model X R(Succ W)K(Succ X)).
Local Abbreviation edge X K:=(ArithmeticOffsetShiftProgram.fact K(Succ X)).
Local Abbreviation sc W R n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition images:=ArithmeticOffsetShiftEnvelopes.limit.
Definition completion B:=Add(ArithmeticInterchangeCarrier.limit(images B))(ArithmeticOffsetScopeOperations.limit(images B)).
Definition price d n t:=Exp(ArithmeticOffsetShiftEnvelopes.exponent d n t).
Lemma completion_ren B f:rn f(completion B)=completion(rn f B).
Proof. unfold completion,images;cbn [rename_term];rewrite ArithmeticInterchangeCarrier.limit_rename,
 ArithmeticOffsetScopeOperations.limit_rename,ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma price_ren d n t f:rn f(price d n t)=price(rn f d)(rn f n)(rn f t).
Proof. unfold price;cbn [rename_term];rewrite ArithmeticOffsetShiftEnvelopes.exponent_rename;reflexivity. Qed.

Theorem compact G B A P R V K I O L n k d t y (src:derives G(raw B A))
 (physical:derives G(raw P R))(old:derives G(graph V P R K))
 (dst:derives G(raw I O))(target:derives G(graph I I O L))(room:le G(images B)I)
 (amount:le G d B)(cutoff:le G k n)(scope:derives G(sc B A n t))(taken:derives G(edge V K k d t y)):
 derives G(And(edge I L k d t y)(Le y(price d n t))).
Proof.
 pose(out:=ArithmeticOffsetShiftTotality.shift_total _ _ _ _ _ _ _ _ _ _ src dst target room amount cutoff scope).
 eapply ex_elim;[exact out|].
 match goal with |-derives (?T::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G T);
 pose(stored:=here J T);pose(canon:=and_right _ _ _(and_right _ _ _ stored))end.
 pose proof(m _ src)as s;pose proof(m _ dst)as q;pose proof(m _ physical)as o;rewrite model_rename in s,q,o.
 pose proof(m _ old)as g;pose proof(m _ target)as p;rewrite ArithmeticOffsetShiftProgram.model_rename in g,p.
 pose proof(m _ taken)as arrived;rewrite ArithmeticOffsetShiftProgram.fact_rename in arrived.
 pose proof(m _ scope)as ns;rewrite fact_rename in ns.
 pose(eq:=Mixed.agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s q p o g(m _ cutoff)ns canon arrived).
 unfold shift_formula;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,price_ren.
 apply and_intro.
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact canon].
 - eapply left_equality;[exact eq|]. pose proof(and_left _ _ _ stored)as bound.
   unfold shift_term in bound;cbn [rename_term]in bound;rewrite ArithmeticOffsetShiftEnvelopes.exponent_rename in bound;exact bound.
Qed.

Theorem at_tables G B A I O L Q S P R V K n k d t y
 (src:derives G(raw B A))(intermediate:derives G(raw I O))(offset:derives G(graph I I O L))
 (image_room:le G(images B)I)(out:derives G(raw Q S))(shift_room:le G(ArithmeticInterchangeCarrier.limit I)Q)
 (scope_room:le G(ArithmeticOffsetScopeOperations.limit I)Q)
 (physical:derives G(raw P R))(old:derives G(graph V P R K))
 (amount:le G d B)(cutoff:le G k n)(scope:derives G(sc B A n t))(taken:derives G(edge V K k d t y)):
 derives G(And(sc Q S(Add n d)y)(And(Le y(price d n t))(Imp(Eq d(Succ Zero))(fact S(Succ Q)Shift[k;t;y])))).
Proof.
 pose(f:=compact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src physical old intermediate offset image_room amount cutoff scope taken).
 pose(C:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters I Q O L S).
 assert(ok:derives G(ArithmeticOffsetShiftCoherenceSetup.conditions C))by
  exact(and_intro _ _ _ intermediate(and_intro _ _ _ offset(and_intro _ _ _ out shift_room))).
 pose(copied:=and_left _ _ _ f).
 apply and_intro;[exact(ArithmeticOffsetScope.scope_offset G C B A n k d t y ok src image_room scope_room amount cutoff scope copied)|].
 apply and_intro;[exact(and_right _ _ _ f)|apply imp_intro].
 eapply(ArithmeticOffsetShiftBridge.one_shift _ C B A n k t y);
  [apply under,ok|apply under,src|apply under,image_room|apply under,cutoff|apply under,scope|].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply here|apply eq_reflexivity|apply eq_reflexivity|apply under,copied].
Qed.
Definition result Q S n k d t y:=And(sc Q S(Add n d)y)(And(Le y(price d n t))
 (Imp(Eq d(Succ Zero))(fact S(Succ Q)Shift[k;t;y]))).
Lemma moved Q S n k d t y f:rename_formula f(result Q S n k d t y)=
 result(rn f Q)(rn f S)(rn f n)(rn f k)(rn f d)(rn f t)(rn f y).
Proof. unfold result;cbn [rename_formula];rewrite !fact_rename,price_ren;reflexivity. Qed.

Theorem tables G B Z (use:forall J f,mv G J f->forall O L,derives J(raw(images(rn f B))O)->
 derives J(graph(images(rn f B))(images(rn f B))O L)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(OriginalPackets.at_model G(images B));intros J f O m _ tab;unfold images in tab;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in tab.
 pose(I:=images(rn f B)).
 eapply ex_elim;[exact(ArithmeticOffsetShiftProgram.exists_model J I O(Succ I)(Succ I))|].
 match goal with |-derives (?T::?J0) _=>pose(v:=ArithmeticSourceModelWitnesses.under_binder J T);pose(tg:=and_right _ _ _(here J0 T))end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (Allocation.compose _ _ _ _ _ m v)(shift_term O)(Var 0)).
 all:assert(eqI:rn Datatypes.S I=images(rn (fun i=>Datatypes.S(f i))B))
  by (change(rn Datatypes.S (ArithmeticOffsetShiftEnvelopes.limit(rn f B))=images(rn (fun i=>Datatypes.S(f i))B));rewrite ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticEquality.rename_term_comp;reflexivity);
  rewrite <-eqI.
 - pose proof(v _ tab)as st;rewrite model_rename in st;exact st.
 - exact tg.
Qed.

Theorem from_scope G B A P R V K Q S n k d t y
 (src:derives G(raw B A))(physical:derives G(raw P R))(old:derives G(graph V P R K))
 (dst:derives G(raw Q S))(room:le G(completion B)Q)
 (amount:le G d B)(cutoff:le G k n)(scope:derives G(sc B A n t))(taken:derives G(edge V K k d t y)):
 derives G(result Q S n k d t y).
Proof.
 eapply(tables G B);intros J f m O L mid edges;rewrite moved.
 pose proof(m _ src)as s;pose proof(m _ dst)as r;pose proof(m _ physical)as p;rewrite model_rename in s,r,p.
 pose proof(m _ old)as g;rewrite ArithmeticOffsetShiftProgram.model_rename in g.
 pose proof(m _ taken)as x;rewrite ArithmeticOffsetShiftProgram.fact_rename in x.
 pose proof(m _ scope)as ns;rewrite fact_rename in ns.
 pose proof(m _ room)as fee;cbn[rename_formula]in fee;rewrite completion_ren in fee.
 exact(at_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s mid edges(reflexive _ _)r
 (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)fee)
 (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _)fee)p g (m _ amount)(m _ cutoff)ns x).
Qed.
Print Assumptions compact.
Print Assumptions from_scope.
