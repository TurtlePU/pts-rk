From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticSourceModelWitnesses
 ArithmeticFactTransport ArithmeticSelectedVariableClassifier ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticOperationLeaves ArithmeticNormalHistoryTraversal ArithmeticLookupConstructors ArithmeticShiftConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticSortedLookupMap ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions.
Module ArithmeticSortedLookupExtension.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticUniversalBlocks.ArithmeticUniversalBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation num B R a i:=(fact R (Succ B) Natural [a;i]).
Local Abbreviation look B R E i c:=(fact R (Succ B) Lookup [E;i;srt c]).
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation mapped:=ArithmeticSortedLookupMap.mapped.
Local Abbreviation rows:=ArithmeticSortedLookupMap.rows.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation box B E:=(Add B E).
Local Abbreviation ask E i c:=(invoke Lookup [E;i;srt c]).
Local Abbreviation copy c:=(invoke Shift [Zero;srt c;srt c]).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac take m H law:=let k:=fresh in pose proof (m _ H) as k;rewrite law in k;exact k.
Definition price G B E i c (I:derives G (Le i B))(C:derives G (Le c B)):
 derives G (And (Le (ask E i c)(it 256 (box B E)))(Le (copy c)(it 256 (box B E)))).
Proof.
 pose (args:=fun j:nat=>match j with 0=>E|1=>i|_=>c end).
 assert (fields:forall j,derives G (Le (args j)(box B E))) by (intros [|[|j]];[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact I|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact C|apply ArithmeticAdditionCancellation.extend_right]]).
 apply and_intro;[pose proof (ArithmeticTermTowerBounds.expression_bound (ask (Var 0)(Var 1)(Var 2)) G args _ fields) as h|pose proof (ArithmeticTermTowerBounds.expression_bound (copy (Var 2)) G args _ fields) as h].
 all:rewrite ArithmeticCallSyntax.invoke_subst in h;eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition setup B R W T C E d V U Z:=And (model B R (Succ B)) (And (model W T (Succ W))(And (Le B W)
 (And (mapped B R W T C E d V) (And (fact T (Succ W) Code [E])(And (fact T (Succ W) Code [U])
 (And (Le (it 256 (box B (exd E U))) W) (fact T (Succ W) Shift [Zero;V;Z]))))))).
Lemma setup_ren B R W T C E d V U Z f:rename_formula f (setup B R W T C E d V U Z)=setup (rn f B)(rn f R)(rn f W)(rn f T)(rn f C)(rn f E)(rn f d)(rn f V)(rn f U)(rn f Z).
Proof. unfold setup;cbn [rename_formula];rewrite !model_rename,ArithmeticSortedLookupMap.mapped_ren,!fact_rename,ArithmeticTermTowerBounds.iterate_rename;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition fresh:=fun G B R W T C E d V A U Z c cv (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv)) (eqs:derives G (Imp (Eq A (srt c))(Eq U (srt c)))) (L:derives G (look B R (exd C A) Zero c)) =>
 let eq0:=ArithmeticSortedLookupMap.zero_value _ _ _ _ _ _ (and_left _ _ _ M) L in imp_elim _ _ _ eqs eq0.
Definition shifted G B R W T C E d V U Z c cv (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv)):
 derives G (fact T (Succ W) Shift [Zero;srt c;srt c]).
Proof.
 assert (bc:derives G (Le c B)) by (apply reflects;exact (field_bound _ _ _ Natural [c;cv] 0 N)).
 eapply (ArithmeticShiftConstructors.copy G false W T Zero c cv);[get M|eapply ArithmeticModelCarrier.original_fact;[get M|get M|get M|exact N]|apply eq_reflexivity|].
 eapply transitive;[eapply and_right;exact (price _ _ (exd E U) Zero c (zero _ _) bc)|get M].
Qed.
Definition append G B R W T C E d V U Z c cv i (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv))
 (I:derives G (Le (Succ i) B))(old:derives G (look W T E i c)):derives G (look W T (exd E U)(Succ i) c).
Proof.
 assert (bc:derives G (Le c B)) by (apply reflects;exact (field_bound _ _ _ Natural [c;cv] 0 N)).
 eapply ArithmeticLookupConstructors.successor;[get M|get M|exact old|exact (shifted _ _ _ _ _ _ _ _ _ _ _ _ _ M N)|eapply transitive;[eapply and_left;exact (price _ _ (exd E U) _ c I bc)|get M]].
Qed.
Definition index (low:bool) i:=if low then i else Succ i.
Definition guard (low:bool) d i:=if low then Le (Succ i) d else Le d i.
Lemma index_ren low i f:rn f (index low i)=index low (rn f i).
Proof. destruct low;reflexivity. Qed.
Lemma guard_ren low d i f:rename_formula f (guard low d i)=guard low (rn f d)(rn f i).
Proof. destruct low;reflexivity. Qed.
Definition at_zero G low B R W T C E d V A U Z c cv (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv)) (eqs:derives G (Imp (Eq A (srt c))(Eq U (srt c))))
 (D:derives G (guard low (Succ d) Zero)) (L:derives G (look B R (exd C A)(index low Zero) c)):derives G (look W T (exd E U) Zero c).
Proof.
 destruct low;[|apply false_elim;eapply imp_elim;[apply (successor_impossible _ d)|eapply transitive;[exact D|apply zero]]].
 pose proof (fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N eqs L) as ea.
 assert (bc:derives G (Le c B)) by (apply reflects;exact (field_bound _ _ _ Natural [c;cv] 0 N)).
 eapply ArithmeticLookupConstructors.zero;[get M|get M| |eapply transitive;[eapply and_left;exact (price _ _ (exd E U) Zero c (zero _ _) bc)|get M]].
 eapply ArithmeticFactTransport.transport;[|exact (shifted _ _ _ _ _ _ _ _ _ _ _ _ _ M N)];pose proof (symmetry _ _ _ ea);fields.
Qed.
Definition at_succ G low B R W T C E d V A U Z c cv i (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv))
 (D:derives G (guard low (Succ d)(Succ i))) (L:derives G (look B R (exd C A)(index low (Succ i)) c)):derives G (look W T (exd E U)(Succ i) c).
Proof.
 assert (bi:derives G (Le (Succ i) B)).
 { destruct low;[apply reflects;exact (field_bound _ _ _ Lookup [exd C A;Succ i;srt c] 1 L)|eapply ArithmeticCallBounds.forget_successor;apply reflects;exact (field_bound _ _ _ Lookup [exd C A;Succ (Succ i);srt c] 1 L)]. }
 pose proof (ArithmeticSortedLookupMap.at_index _ B R W T C E d V i c cv ltac:(get M) (ArithmeticCallBounds.forget_successor _ _ _ bi) N) as row.
 eapply (append _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N bi);destruct low.
 - eapply imp_elim;[eapply imp_elim;[eapply and_left;exact row|apply reflects;exact D]|eapply ArithmeticOuterCodomainVariable.lookup_sort;[get M|exact L]].
 - eapply imp_elim;[eapply imp_elim;[do 2 eapply and_right;exact row|apply reflects;exact D]|eapply ArithmeticOuterCodomainVariable.lookup_sort;[get M|exact L]].
Qed.
Definition at_selected G B R W T C E d V A U Z c cv (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv))
 (L:derives G (look B R (exd C A)(Succ d) c)):derives G (Eq Z (srt c)).
Proof.
 pose proof (ArithmeticSortedLookupMap.at_index _ B R W T C E d V Zero c cv ltac:(get M) (zero _ _) N) as row.
 pose proof (ArithmeticOuterCodomainVariable.lookup_sort _ _ _ _ _ _ _ (and_left _ _ _ M) L) as p.
 pose proof (imp_elim _ _ _ (and_left _ _ _ (and_right _ _ _ row)) p) as eqs.
 assert (sh:derives G (fact T (Succ W) Shift [Zero;V;Z])) by (get M).
 eapply (ArithmeticOperationLeaves.shift_sort_value G W T (Succ W) Zero c Z);[get M|eapply ArithmeticFactTransport.transport;[|exact sh];fields].
Qed.
Definition split_index G i X (z:forall J f,ext G J f->derives J (Eq (rn f i) Zero)->derives J (rename_formula f X))
 (s:forall J f j,ext G J f->derives J (Eq (rn f i)(Succ j))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply or_elim;[apply (ArithmeticNormalHistoryTraversal.split G i)| |].
 - assert (m:ext G (Eq i Zero::G) (fun j=>j)) by (intros A h;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact h).
   specialize (z _ _ m);rewrite ArithmeticInductionSyntax.rename_identity in z;apply z;change (derives (Eq i Zero::G) (rename_formula (fun j=>j) (Eq i Zero)));rewrite ArithmeticInductionSyntax.rename_identity;apply here.
 - eapply ex_elim;[apply here|].
   match goal with |-derives (?A::_) _=>pose (U:=BEx i (Eq (shift_term i)(Succ(Var 0))));pose (m:=ArithmeticSourceModelWitnesses.under_binder (U::G) A) end.
   eapply (s _ S (Var 0));[intros A h;apply m,under;exact h|eapply and_right;apply here].
Qed.
Definition by_index G low B R W T C E d A U c i j (E0:derives G (Eq i j)) (D:derives G (guard low (Succ d) i))
 (L:derives G (look B R (exd C A)(index low i) c))
 (use:derives G (guard low (Succ d) j)->derives G (look B R (exd C A)(index low j) c)->derives G (look W T (exd E U) j c)):derives G (look W T (exd E U) i c).
Proof.
 assert (eq0:derives G (Eq (index low i)(index low j))) by (destruct low;[exact E0|apply successor;exact E0]).
 assert (dd:derives G (guard low (Succ d) j)) by (destruct low;[eapply left_equality;[apply successor;exact E0|exact D]|eapply right_equality;[exact E0|exact D]]).
 assert (ll:derives G (look B R (exd C A)(index low j) c)) by (eapply ArithmeticFactTransport.transport;[|exact L];fields).
 pose proof (symmetry _ _ _ E0) as back;eapply ArithmeticFactTransport.transport;[|exact (use dd ll)];fields.
Qed.
Definition other G low B R W T C E d V A U Z c cv i (M:derives G (setup B R W T C E d V U Z)) (N:derives G (num B R c cv)) (eqs:derives G (Imp (Eq A (srt c))(Eq U (srt c))))
 (D:derives G (guard low (Succ d) i)) (L:derives G (look B R (exd C A)(index low i) c)):derives G (look W T (exd E U) i c).
Proof.
 eapply (split_index G i);[intros J f m e|intros J f j m e].
 all:rewrite fact_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;
 pose proof (m _ D) as dd;rewrite guard_ren in dd;
 pose proof (m _ L) as ll;rewrite fact_rename in ll;cbn [map] in ll;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,index_ren in ll;
 pose proof (m _ M) as mm;rewrite setup_ren in mm;pose proof (m _ N) as nn;rewrite fact_rename in nn;
 eapply (by_index _ low _ _ _ _ _ _ _ _ _ _ _ _ e dd ll);intros di li.
 - eapply (at_zero _ low _ _ _ _ _ _ _ _ _ _ _ _ _ mm nn);[pose proof (m _ eqs) as eq0;cbn [rename_formula] in eq0;rewrite ArithmeticArgumentPruning.unary_rename in eq0;exact eq0|exact di|exact li].
 - eapply (at_succ _ low _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm nn di li).
Qed.
Theorem extension G B R W T C E d V A U Z (M:derives G (setup B R W T C E d V U Z))
 (domain:forall J f c cv,ext G J f->derives J (num (rn f B)(rn f R) c cv)->derives J (Imp (Eq (rn f A)(srt c))(Eq (rn f U)(srt c)))):
 derives G (mapped B R W T (exd C A)(exd E U)(Succ d) Z).
Proof.
 apply ArithmeticSortedLookupMap.pack;intros J f i c cv m nn;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ M) as mm;rewrite setup_ren in mm;pose proof (domain _ _ _ _ m nn) as eqs.
 unfold rows;apply and_intro;[|apply and_intro].
 - apply imp_intro,imp_intro;eapply (other _ true _ _ _ _ _ _ _ _ _ _ _ _ _ i);[apply under,under;exact mm|apply under,under;exact nn|apply under,under;exact eqs|apply under,here|apply here].
 - apply imp_intro;eapply at_selected;[apply under;exact mm|apply under;exact nn|apply here].
 - apply imp_intro,imp_intro;eapply (other _ false _ _ _ _ _ _ _ _ _ _ _ _ _ i);[apply under,under;exact mm|apply under,under;exact nn|apply under,under;exact eqs|apply under,here|apply here].
Qed.
End ArithmeticSortedLookupExtension.
Print Assumptions ArithmeticSortedLookupExtension.extension.
