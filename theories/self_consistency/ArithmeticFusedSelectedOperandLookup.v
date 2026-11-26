(** Both sources of a true query use fixed finite tables. The operator
    query and its intrinsic caller price retain their previous chart; an
    operand lookup records the product of the argument's own original type. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFiniteSetActions ArithmeticFiniteSets ArithmeticCallArguments ArithmeticCallBounds ArithmeticRankStampNodes ArithmeticRankStampChildren
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQueryCopy
 ArithmeticFusedSelectedSpineSyntax ArithmeticInductionSyntax ArithmeticFusedSelectedOperandQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedOperandLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation book:=ArithmeticFusedSelectedOperandQuery.book.
Local Abbreviation source:=ArithmeticFusedSelectedOperandQuery.source. Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data.
Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell. Local Abbreviation store:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation ask:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Definition aux (p:fs):=store p(p 31)(p 30).
Definition query (p:fs) d n t l i j:=Or(cell p d n t l i j)(And(Eq d Zero)(cell(aux p)Zero n t l i j)).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive query
 (fun _ _ _ _ _ _ _=>ltac:(unfold query,cell;repeat first[apply ArithmeticCheckerFacts.fact_bounded|constructor]))
 (fun p q d n t l i j E=>ltac:(unfold query,aux,store,cell;rewrite (E 29),(E 30),(E 31);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query,cell;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.fact_rename;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query,cell;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;reflexivity)).
Definition original G b p n t l i j (K:derives G(ask ArithmeticFusedSelectedQuery.motive b p n t l i j)):derives G(ask motive b p n t l i j).
Proof. apply or_left;exact K. Defined.
Definition all_fields G X w s (S:derives G(source X w s)):forall i,i<28->derives G(Le(s i)(width X w)).
Proof.
 pose (old:=and_left _ _ _ S);pose (graded:=and_right _ _ _ (and_right _ _ _ S));pose (left:=and_left _ _ _ graded);pose (right:=and_right _ _ _ graded).
 intros i h;destruct (Compare_dec.lt_dec i 22) as [first|rest];[exact (ArithmeticFusedSelectedQueryCopy.all_fields _ _ _ _ old i first)|].
 eapply transitive;[|exact (ArithmeticFusedSelectedQueryCopy.includes_source G X w)].
  apply ArithmeticRankStampNodes.capacity.
 do 22(destruct i as [|i];[lia|]);destruct i as [|[|[|[|[|[|i]]]]]];try lia.
 - apply ArithmeticRankStampNodes.width_le;exact (ArithmeticRankStampNodes.visible G (obs X) _ _ _ _ 2 (and_left _ _ _ left)).
 - apply ArithmeticRankStampNodes.width_le;exact (ArithmeticRankStampNodes.visible G (obs X) _ _ _ _ 2 (and_left _ _ _ right)).
 - exact (ArithmeticRankStampChildren.num_width G (obs X) _ _ 0 (and_right _ _ _ left)).
 - exact (ArithmeticRankStampChildren.num_width G (obs X) _ _ 1 (and_right _ _ _ left)).
 - exact (ArithmeticRankStampChildren.num_width G (obs X) _ _ 0 (and_right _ _ _ right)).
 - exact (ArithmeticRankStampChildren.num_width G (obs X) _ _ 1 (and_right _ _ _ right)).
Defined.
Theorem operand G X w p s (S:derives G(source X w s))(B:derives G(book X w(p 31)))(lim:p 30=cap X w):
 derives G(ask motive true p (w 3)(s 18)(s 20)(s 25)(s 27)).
Proof.
 pose (k:=ArithmeticFusedSelectedOperandQuery.key w s);pose (small:=all_fields G X w s S).
 assert (n:derives G(Le(w 3)(width X w))) by (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticCallBounds.forget_successor,reflexive).
 assert (room:derives G(Le k(cap X w))) by
  (unfold k,ArithmeticFusedSelectedOperandQuery.key,cap,code;cbn zeta;repeat first [exact n|apply small;lia|apply zero|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]).
 apply or_right,and_intro;[apply eq_reflexivity|].
 eapply ArithmeticFusedSelectedQuery.install with (A:=ArithmeticFusedSelectedOperandQuery.predicate X w).
 - change (derives G(ArithmeticFiniteSets.realizes (ArithmeticFusedSelectedOperandQuery.predicate X w)(p 31)(Succ(p 30))));rewrite lim;exact B.
 - change (derives G(Le k(p 30)));rewrite lim;exact room.
 - rewrite ArithmeticFusedSelectedOperandQuery.predicate_inst;eapply (ArithmeticFusedSelectedOperandQuery.put G X w k s);[apply and_intro;[apply eq_reflexivity|exact S]|exact small].
Qed.
Definition split G X w p n t l i j result (B:derives G(book X w(p 31)))(lim:p 30=cap X w)(K:derives G(ask motive true p n t l i j))
 (op:forall J,mv G J (fun i=>i)->derives J(ask ArithmeticFusedSelectedQuery.motive true p n t l i j)->derives J result)
 (use:forall J f s,mv G J f->derives J(source(ren f X)(act f w)s)->derives J(And(Eq(rn f n)(rn f(w 3)))
 (And(Eq(rn f t)(s 18))(And(Eq(rn f l)(s 20))(And(Eq(rn f i)(s 25))(Eq(rn f j)(s 27))))))->derives J(rename_formula f result)):derives G result.
Proof.
 eapply or_elim;[exact K|eapply op;[intros A a;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact a|apply here]|].
 assert (tab:derives G(ArithmeticFiniteSets.realizes (ArithmeticFusedSelectedOperandQuery.predicate X w)(p 31)(Succ(p 30)))) by (rewrite lim;exact B).
 match goal with |- derives (?head::?G0) _=>pose proof (ArithmeticFusedSelectedQuery.read (head::G0) (aux p) (ArithmeticFusedSelectedOperandQuery.predicate X w) Zero n t l i j (under G0 head _ tab)(and_right _ _ _ (here G0 head))) as val end.
 rewrite ArithmeticFusedSelectedOperandQuery.predicate_inst in val.
 eapply ArithmeticFusedSelectedOperandQuery.open_value;[exact val|];intros J f s m M;pose (W:=act f w).
 pose proof (and_left _ _ _ M) as E;rewrite ArithmeticFusedSelectedQueryTable.code_ren in E.
 pose (field:=fun k=>ArithmeticCallArguments.argument J Context Context [Zero;rn f n;rn f t;rn f l;rn f i;rn f j][Zero;W 3;s 18;s 20;s 25;s 27] k E).
 eapply (use J f s);[intros A a;apply m,under;exact a|eapply and_right;exact M|].
 repeat apply and_intro;first [exact (field 1)|exact (field 2)|exact (field 3)|exact (field 4)|exact (field 5)].
Defined.
End ArithmeticFusedSelectedOperandLookup.
Print Assumptions ArithmeticFusedSelectedOperandLookup.operand.
