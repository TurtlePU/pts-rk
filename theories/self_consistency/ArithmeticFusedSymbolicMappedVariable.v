(** A mapped telescope and its typed substitution operand close the
    variable leaf of a sorted product subtree in all three index cases. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticSortedLookupMap
 ArithmeticSubstitutionVariableCases ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableTarget ArithmeticFusedSymbolicLookupGrade ArithmeticSourceModelWitnesses
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticProjectedBinderWeakening ArithmeticTypedSourcePackets ArithmeticDiscreteOrder ArithmeticCallBounds.
Module ArithmeticFusedSymbolicMappedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation get Q D i c:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Lookup [D;i;srt c]).
Local Abbreviation map0 Q Z:=(ArithmeticSortedLookupMap.mapped (syntax_bound Q)(syntax_table Q)(syntax_bound Z)(syntax_table Z)).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation needed:=ArithmeticFusedSymbolicVariableTarget.needed.
Local Abbreviation facts:=ArithmeticFusedSymbolicVariableSource.facts. Local Abbreviation index:=ArithmeticFusedSymbolicVariableSource.index.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition guard q k i:=match q with Below=>Le (Succ i)k|Selected=>Eq Zero Zero|Above=>Le k i end.
Lemma guard_ren q k i f:rename_formula f (guard q k i)=guard q (rn f k)(rn f i). Proof. destruct q;reflexivity. Qed.
Lemma needed_ren q Z n D U c i f:rename_formula f (needed q Z n D U (srt c) i)=
 needed q (rename_parameters f Z)(rn f n)(rn f D)(rn f U)(srt(rn f c))(rn f i).
Proof. destruct q;unfold needed;first [rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename;reflexivity|
 rewrite fact_rename;cbn [map];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity]. Qed.
Lemma index_ren q i k f:rn f(index q i k)=index q(rn f i)(rn f k). Proof. destruct q;reflexivity. Qed.
Definition use G q Q Z n C k U c D V i (mq:derives G (conditions Q))(rows:derives G (map0 Q Z C D k V))
 (operand:derives G (typed Z n D U V))(src:derives G (get Q C (index q i k)c))(test:derives G (guard q k i)):
 derives G (needed q Z n D U (srt c)i).
Proof.
 eapply ArithmeticFusedSymbolicLookupGrade.lookup;[exact (original_model _ _ mq)|exact src|].
 intros J f cv m nv;rewrite needed_ren;pose (P:=rename_parameters f Q);pose (W:=rename_parameters f Z).
 pose proof (m _ rows) as mapped;rewrite ArithmeticSortedLookupMap.mapped_ren in mapped.
 pose proof (m _ src) as lk;rewrite fact_rename in lk;cbn [map] in lk;rewrite ArithmeticArgumentPruning.unary_rename,index_ren in lk.
 pose proof (m _ test) as dd;rewrite guard_ren in dd. pose proof (m _ operand) as unit;rewrite ArithmeticProjectedBinderWeakening.typed_ren in unit.
 pose (bd:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup [rn f C;index q (rn f i)(rn f k);srt(rn f c)]1 lk)).
 pose (pick:=fun j=>ArithmeticSortedLookupMap.at_index J _ _ _ _ _ _ _ _ j (rn f c) cv mapped).
 destruct q.
 - pose (sel:=pick _ bd nv). eapply imp_elim;[eapply imp_elim;[exact (and_left _ _ _ sel)|exact dd]|exact lk].
 - pose (sel:=pick Zero (zero _ _)nv). pose (same:=imp_elim _ _ _ (and_left _ _ _ (and_right _ _ _ sel))lk).
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ unit)];eqs|exact (and_right _ _ _ unit)].
 - pose (sel:=pick _ (ArithmeticCallBounds.forget_successor _ _ _ bd) nv). eapply imp_elim;[eapply imp_elim;[exact (and_right _ _ _ (and_right _ _ _ sel))|exact dd]|exact lk].
Qed.
Definition obligations G Q Z n C k U a c x h z D V (mq:derives G (conditions Q))(rows:derives G (map0 Q Z C D k V))(operand:derives G (typed Z n D U V)):
 ArithmeticFusedSymbolicVariableTarget.obligations G Q Z n C k U a (srt c)x h z D (srt c).
Proof.
 intros J f q i b m data;rewrite ArithmeticArgumentPruning.unary_rename in *.
 eapply (use J q (rename_parameters f Q)(rename_parameters f Z)(rn f n)(rn f C)(rn f k)(rn f U)(rn f c)(rn f D)(rn f V)i).
 - rewrite <-conditions_rename;apply m;exact mq.
 - pose proof (m _ rows) as rr;rewrite ArithmeticSortedLookupMap.mapped_ren in rr;exact rr.
 - rewrite <-ArithmeticProjectedBinderWeakening.typed_ren;apply m;exact operand.
 - field data.
 - destruct q;[field data|apply eq_reflexivity|field data].
Qed.
End ArithmeticFusedSymbolicMappedVariable.
Print Assumptions ArithmeticFusedSymbolicMappedVariable.obligations.
