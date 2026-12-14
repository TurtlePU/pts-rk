(** Complete rank-zero product and abstraction conclusions for a selected
    child frame. Both use the same scoped input allowance as the application
    clause. The restored bounds do not grow with the binder's outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormalOperations ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedSort ArithmeticTypedBinders
 ArithmeticTypedReplacementSyntax ArithmeticBinaryConstructors ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult
 ArithmeticJointStructuralCases ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroApplicationRoom ArithmeticFusedZeroBinderRoom
 ArithmeticFusedZeroBinderTyping ArithmeticFusedZeroHead ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticFusedBinderAssembly ArithmeticHereditaryFunctionality.
Module ArithmeticFusedZeroBinderClosure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroTypedApplication.ArithmeticFusedZeroTypedApplication.
Definition source_field G P k C t A i B (HP:derives G (typing P k C t A)) (H:derives G (Le (normal_bound P) B)):
 derives G (Le (nth i [k;C;t;A] Zero) B).
Proof. eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A] i HP)|exact H]. Defined.
Section Binder.
Context (G:list formula) (P S N Q:parameters) (allowance cap k C n D E Y A B a av b bv X AX Z BZ:term).
Let H:=ArithmeticFusedZeroApplicationRoom.size allowance.
Context (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (SN:derives G (Le (syntax_bound N) (syntax_bound Q))) (NN:derives G (Le (normal_bound N) (normal_bound Q)))
 (source_bound:derives G (Le (normal_bound P) allowance))
 (current:derives G (ArithmeticFusedZeroApplicationRoom.context allowance n k E))
 (child:derives G (ArithmeticFusedZeroApplicationRoom.context allowance (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (dc:derives G (Le D cap)) (syntax_room:derives G (Le H (syntax_bound N))) (worker_room:derives G (Le H (worker_bound N)))
 (WH:derives G (Le (ArithmeticFusedZeroBinderRoom.worker H) (worker_bound N)))
 (TH:derives G (Le (ArithmeticFusedZeroBinderRoom.normal H cap) (normal_bound Q)))
 (QS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound Q)))
 (QN:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound Q)))
 (SE:derives G (scoped N n k E)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (SL:derives G (scoped N (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (sA:derives G (typing P k C A (unary TSort a)))
 (sB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (grade Q a av)) (NB:derives G (grade Q b bv))
 (PA:derives G (point S N Q Zero k C n D E A (unary TSort a) X AX))
 (PB:derives G (point S N Q Zero (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
    (ArithmeticLiftedEnvironmentSyntax.lifted Y) B (unary TSort b) Z BZ)).
Let extend t (bt:derives G (Le t allowance)):derives G (Le t H):=
 transitive G _ _ _ bt (ArithmeticFusedZeroApplicationRoom.data_cover G allowance).
Let bn:=extend _ (and_left _ _ _ current).
Let be:=extend _ (and_right _ _ _ (and_right _ _ _ current)).
Let ba:=source_field G P _ _ _ _ 2 allowance sA source_bound.
Let bb:=source_field G P _ _ _ _ 2 allowance sB source_bound.
Let rx:=and_left _ _ _ PA.
Let rz:=and_left _ _ _ PB.
Let nx:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PA))).
Let nz:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PB))).
Let tx:=at_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN PA.
Let tz:=at_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN PB.
Definition fields_in (fa:derives G (ArithmeticHereditaryNormalSyntax.normal N k A))
 (fb:derives G (ArithmeticHereditaryNormalSyntax.normal N (Succ k) B)):derives G (And (Le X H) (Le Z H)).
Proof.
 apply and_intro;[exact (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN syntax_room worker_room current ba fa SE rx)|
 exact (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN syntax_room worker_room child bb fb SL rz)].
Defined.
Definition product_in c cv (ty:derives G (typing P k C (binary TPi A B) (unary TSort c)))
 (norm:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TPi A B)))
 (NC:derives G (grade N c cv)) (MX:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Maximum [Succ av;bv;cv])):
 derives G (And (point S N Q Zero k C n D E (binary TPi A B) (unary TSort c) (binary TPi X Z) (unary TSort c))
 (And (Le (binary TPi X Z) H) (Le (unary TSort c) H))).
Proof.
 pose proof (ArithmeticFusedZeroHead.children _ N ArithmeticBinaryConstructors.PiNode _ _ _ MN norm) as nc.
 pose proof (fields_in (and_left _ _ _ nc) (and_right _ _ _ nc)) as BZL.
 pose proof (and_left _ _ _ BZL) as bx. pose proof (and_right _ _ _ BZL) as bz.
 pose proof (ArithmeticFusedZeroBinderRoom.pi _ H _ _ bx bz) as bp.
 pose proof (source_field G P _ _ _ _ 2 allowance ty source_bound) as bs.
 pose proof (extend _ (source_field G P _ _ _ _ 3 allowance ty source_bound)) as bc.
 pose proof (ArithmeticFusedZeroBinderRoom.plain _ H _ bc) as bcL.
 pose proof (ArithmeticFusedZeroBinderRoom.replacing _ N H _ _ _ _ WH bn be (extend _ bs) bp) as rh.
 pose proof (ArithmeticFusedZeroBinderRoom.replacing _ N H _ _ _ _ WH bn be bc bcL) as rc.
 pose proof (ArithmeticFusedZeroBinderRoom.typing _ Q H cap _ _ _ _ TH bn dc bp bcL) as th.
 pose proof (ArithmeticHereditaryConstructors.replace_product G _ _ _ _ Zero n E A B X Z Y (worker_model _ _ MN) rx SH rz rh) as RF.
 pose proof (ArithmeticHereditaryNormalOperations.root_field _ N ArithmeticHereditaryProgram.Replace [Zero;n;E;unary TSort c;unary TSort c] 1 rc) as nw.
 pose proof (ArithmeticHereditaryNormalOperations.root_field _ N ArithmeticHereditaryProgram.Replace [Zero;n;E;unary TSort c;unary TSort c] 4 rc) as cw.
 pose proof (ArithmeticHereditaryConstructors.replace_sort G _ _ _ _ Zero n E c (worker_model _ _ MN)
    (ArithmeticTypedSort.scope_sort G N n c cv MN NC nw cw) rc) as RC.
 apply and_intro.
 - apply and_intro;[exact RF|apply and_intro;[exact RC|apply and_intro]].
   + exact (ArithmeticFusedZeroBinderTyping.product G Q n D X Z a av b bv H MQ QS QN bn bx nx tx tz NA NB c cv
     (ArithmeticJointStructuralCases.original_fact _ N Q Natural _ MN MQ SN NC) MX th).
   + apply and_intro;[exact (ArithmeticJointStructuralCases.normal_output _ N Q _ _ _ _ _ MN MQ SN NN NE RF)|].
     apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedBinders.product_not_lambda|apply here].
 - apply and_intro;[exact (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN syntax_room worker_room current bs norm SE RF)|exact bc].
Defined.
Definition abstraction_in t T K (ty:derives G (typing P k C (binary TLam A t) (binary TPi A B)))
 (norm:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TLam A t)))
 (classifier:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TPi A B)))
 (st:derives G (typing P (Succ k) (binary GExtend C A) t B))
 (Pt:derives G (point S N Q Zero (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) t B T K)):
 derives G (And (point S N Q Zero k C n D E (binary TLam A t) (binary TPi A B) (binary TLam X T) (binary TPi X Z))
 (And (Le (binary TLam X T) H) (Le (binary TPi X Z) H))).
Proof.
 pose proof (ArithmeticFusedZeroHead.children _ N ArithmeticBinaryConstructors.LamNode _ _ _ MN norm) as nc.
 pose proof (ArithmeticFusedZeroHead.children _ N ArithmeticBinaryConstructors.PiNode _ _ _ MN classifier) as pc.
 pose proof (fields_in (and_left _ _ _ nc) (and_right _ _ _ pc)) as BZL.
 pose proof (and_left _ _ _ BZL) as bx. pose proof (and_right _ _ _ BZL) as bz.
 pose proof (source_field G P _ _ _ _ 2 allowance st source_bound) as bt.
 pose proof (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN syntax_room worker_room child bt
 (and_right _ _ _ nc) SL (and_left _ _ _ Pt)) as bT.
 pose proof (ArithmeticFusedZeroBinderRoom.pi _ H _ _ bx bz) as bp.
 pose proof (ArithmeticFusedZeroBinderRoom.lam _ H _ _ bx bT) as bl.
 pose proof (source_field G P _ _ _ _ 2 allowance ty source_bound) as bs.
 pose proof (source_field G P _ _ _ _ 3 allowance ty source_bound) as bc.
 pose proof (ArithmeticFusedZeroBinderRoom.replacing _ N H _ _ _ _ WH bn be (extend _ bs) bl) as rh.
 pose proof (ArithmeticFusedZeroBinderRoom.replacing _ N H _ _ _ _ WH bn be (extend _ bc) bp) as rc.
 pose proof (ArithmeticFusedZeroBinderRoom.typing _ Q H cap _ _ _ _ TH bn dc bl bp) as th.
 pose proof (ArithmeticHereditaryConstructors.replace_lambda G _ _ _ _ Zero n E A t X T Y (worker_model _ _ MN) rx SH (and_left _ _ _ Pt) rh) as RF.
 pose proof (ArithmeticHereditaryConstructors.replace_product G _ _ _ _ Zero n E A B X Z Y (worker_model _ _ MN) rx SH rz rc) as RC.
 assert (ttyped:derives G (typing Q (Succ n) (binary GExtend D X) T Z)) by
 (eapply ArithmeticFusedBinderAssembly.typed_classifier;[eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));
 [exact (ArithmeticFusedBinderAssembly.functional _ _ MN)|eapply and_left;eapply and_right;exact Pt|exact rz]|eapply and_left;do 2 eapply and_right;exact Pt]).
 apply and_intro.
 - apply and_intro;[exact RF|apply and_intro;[exact RC|apply and_intro]].
   + exact (ArithmeticFusedZeroBinderTyping.lambda G Q n D X Z T a av b bv H MQ QS QN bn bx nx tx tz NA NB nz ttyped th).
   + apply and_intro;[exact (ArithmeticJointStructuralCases.normal_output _ N Q _ _ _ _ _ MN MQ SN NN NE RF)|].
     apply imp_intro,false_elim;eapply imp_elim;[apply here|apply ArithmeticTypedEnvironment.lambda_intro].
 - apply and_intro;[exact (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN syntax_room worker_room current bs norm SE RF)|
 exact (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN syntax_room worker_room current bc classifier SE RC)].
Defined.
End Binder.
Section OriginalBinder.
Context (G:list formula) (P N Q:parameters) (allowance cap k C n D E Y A B a av b bv X AX Z BZ:term).
Let H:=ArithmeticFusedZeroApplicationRoom.size allowance.
Context (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (SN:derives G (Le (syntax_bound N) (syntax_bound Q))) (NN:derives G (Le (normal_bound N) (normal_bound Q)))
 (source_bound:derives G (Le (normal_bound P) allowance))
 (current:derives G (ArithmeticFusedZeroApplicationRoom.context allowance n k E))
 (child:derives G (ArithmeticFusedZeroApplicationRoom.context allowance (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (dc:derives G (Le D cap)) (syntax_room:derives G (Le H (syntax_bound N))) (worker_room:derives G (Le H (worker_bound N)))
 (WH:derives G (Le (ArithmeticFusedZeroBinderRoom.worker H) (worker_bound N)))
 (TH:derives G (Le (ArithmeticFusedZeroBinderRoom.normal H cap) (normal_bound Q)))
 (QS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound Q)))
 (QN:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound Q)))
 (SE:derives G (scoped N n k E)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (SL:derives G (scoped N (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (sA:derives G (typing P k C A (unary TSort a)))
 (sB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (grade Q a av)) (NB:derives G (grade Q b bv))
 (PA:derives G (point P N Q Zero k C n D E A (unary TSort a) X AX))
 (PB:derives G (point P N Q Zero (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
    (ArithmeticLiftedEnvironmentSyntax.lifted Y) B (unary TSort b) Z BZ)).
Definition fields (fa:derives G (ArithmeticHereditaryNormalSyntax.normal N k A))
 (fb:derives G (ArithmeticHereditaryNormalSyntax.normal N (Succ k) B)):derives G (And (Le X H) (Le Z H)).
Proof. exact (fields_in G P P N Q allowance k C n D E Y A B a b X AX Z BZ MN source_bound current child syntax_room worker_room SE SL sA sB PA PB fa fb). Defined.
Definition product c cv (ty:derives G (typing P k C (binary TPi A B) (unary TSort c)))
 (norm:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TPi A B)))
 (NC:derives G (grade N c cv)) (MX:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Maximum [Succ av;bv;cv])):
 derives G (And (point P N Q Zero k C n D E (binary TPi A B) (unary TSort c) (binary TPi X Z) (unary TSort c))
 (And (Le (binary TPi X Z) H) (Le (unary TSort c) H))).
Proof. exact (product_in G P P N Q allowance cap k C n D E Y A B a av b bv X AX Z BZ MN MQ SN NN source_bound current child dc syntax_room worker_room WH TH QS QN SE NE SH SL sA sB NA NB PA PB c cv ty norm NC MX). Defined.
Definition abstraction t T K (ty:derives G (typing P k C (binary TLam A t) (binary TPi A B)))
 (norm:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TLam A t)))
 (classifier:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TPi A B)))
 (st:derives G (typing P (Succ k) (binary GExtend C A) t B))
 (Pt:derives G (point P N Q Zero (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) t B T K)):
 derives G (And (point P N Q Zero k C n D E (binary TLam A t) (binary TPi A B) (binary TLam X T) (binary TPi X Z))
 (And (Le (binary TLam X T) H) (Le (binary TPi X Z) H))).
Proof. exact (abstraction_in G P P N Q allowance cap k C n D E Y A B a av b bv X AX Z BZ MN MQ SN NN source_bound current child dc syntax_room worker_room WH TH QS QN SE NE SH SL sA sB NA NB PA PB t T K ty norm classifier st Pt). Defined.
End OriginalBinder.
End ArithmeticFusedZeroBinderClosure.
Print Assumptions ArithmeticFusedZeroBinderClosure.product_in.
Print Assumptions ArithmeticFusedZeroBinderClosure.abstraction_in.
Print Assumptions ArithmeticFusedZeroBinderClosure.product.
Print Assumptions ArithmeticFusedZeroBinderClosure.abstraction.
