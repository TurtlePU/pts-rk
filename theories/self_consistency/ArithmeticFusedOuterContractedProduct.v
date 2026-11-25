(** Recover the rank of the returned product at the physical function row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureWindow ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureApplicationInputs ArithmeticFusedFutureApplicationOutputs ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationChildren
 ArithmeticFusedOuterApplicationWindow ArithmeticFusedOuterApplicationReadback ArithmeticFusedOuterBinderInputs ArithmeticFusedMemoryActivation ArithmeticFusedMemoryResult
 ArithmeticFusedIndexedMemoryNamed ArithmeticFusedIndexedMemoryResult ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureTypingDepth ArithmeticFusedPrepaidBudgetRule
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedFramedFunding ArithmeticFusedFutureGuardedFrame ArithmeticFusedBinderAssembly ArithmeticFusedPhysicalPrices
 ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureBinderExecution ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticDomainSyntax ArithmeticQuoteOutputSyntax.
Module ArithmeticFusedOuterContractedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection
 ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute. Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation pm:=ArithmeticFusedOuterApplicationChildren.map.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Module Fam:=ArithmeticFusedOuterApplicationFamily.ArithmeticFusedOuterApplicationFamily.
Module Back:=ArithmeticFusedOuterApplicationReadback.ArithmeticFusedOuterApplicationReadback.
Module Act:=ArithmeticFusedMemoryActivation.ArithmeticFusedMemoryActivation.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition carry G J i X u V q H B VB (mv:ArithmeticFusedZeroFrameWitnesses.move G J i) (b:named G X u V q H B VB):
 named J (move i X)(pm i u)(pm i V)(pm i q)(rn i H)(rn i B)(rn i VB).
Proof.
 constructor;[exact (keep _ _ _ _ _ _ _ _ mv (chosen b))| | |].
 - pose proof (mv _ (small b)) as y;cbn [rename_formula] in y;rewrite bound_ren in y;exact y.
 - pose proof (mv _ (small_type b)) as y;cbn [rename_formula] in y;rewrite bound_ren in y;exact y.
 - pose proof (mv _ (range0 b)) as y;unfold range_point in y;rewrite ArithmeticFusedOuterBinderInputs.point_ren,
   ArithmeticFusedFutureBinderExecution.child_ren,ArithmeticFusedFutureBinderExecution.after_ren,ArithmeticArgumentPruning.unary_rename in y;exact y.
Defined.
Section Named.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB:term) (b:named G X u V q H B VB).
Let s:=physical X. Let v:=current X. Let p:=assignment X. Let O:=observer X. Let g:=grade X.
Let l:=locals (chosen b). Let r:=prepared l. Let fr:=frame0 r. Let c:=scene r.
Let st:=ArithmeticFusedFutureFamilyContext.facts fr ArithmeticFusedFutureFamilyContext.Started.
Let mo:=ArithmeticFusedFutureFamilyContext.facts fr ArithmeticFusedFutureFamilyContext.OriginModel.
Let seed:=ArithmeticFusedFramedFunding.seed s. Let high:=abs0 O (Succ g).
Let out0:=Back.outputs _ _ _ _ _ _ _ _ b.
Definition originals i:derives G (typing (origin s)
 (match i with Range=>Succ (arity v)|_=>arity v end)
 (match i with Range=>binary GExtend (domain v)(p 4)|_=>domain v end)
 (ArithmeticFusedOuterApplicationChildren.tm p i) (ArithmeticFusedOuterApplicationChildren.ty p i)).
Proof.
 pose proof (ArithmeticFusedOuterApplicationWindow.typed _ _ _ _ _ _ _ _ _ _ _ _ _ c i) as h.
 destruct i;unfold v,current;cbn [ArithmeticFusedFutureWindow.narrow arity domain];
 rewrite (Fam.arity_eq c),(Fam.domain_eq c);exact h.
Defined.
Definition numbers (i:bool):derives G (grd (origin s) (p (if i then 9 else 11))(p (if i then 10 else 12))).
Proof. destruct i;[exact (ArithmeticFusedOuterApplicationChildren.outside (Fam.source c) ArithmeticFusedOuterApplicationChildren.DomainGrade)|
 exact (ArithmeticFusedOuterApplicationChildren.outside (Fam.source c) ArithmeticFusedOuterApplicationChildren.CodomainGrade)]. Defined.
Definition function_point:derives G (ArithmeticFusedIndexedMemoryResult.point O (source s) (tick v) (local s v)
 (ArithmeticFusedFutureGuardedFrame.worlds s v) seed high (p 2)(pi (p 4)(p 5))(u 1)(pi (u 0) B)).
Proof.
 eapply ArithmeticFusedIndexedMemoryNamed.reclassify;[exact (Back.local_point _ _ _ _ _ _ _ _ b 1 ltac:(lia))|
 apply symmetry;exact (Back.classifier_eq _ _ _ _ _ _ _ _ b Function)].
Defined.
Definition target:=classified (interpretation s) one (depth v) (context v) (pi (u 0) B).
Definition selected c0 cv d (sel:derives G (class_point (classifier s) one (arity v) (domain v) (pi (p 4)(p 5)) c0 cv))
 (read:derives G (ArithmeticFusedBinderAssembly.read (interpretation s) (depth v) (u 0) d)):derives G target.
Proof.
 pose (ta:=ArithmeticFusedPrepaidBudgetRule.typed G s v (width0 X)(box X) _ _ _ _ fr (originals Domain)).
 pose (tb:=ArithmeticFusedPrepaidBudgetRule.typed G s v (width0 X)(box X) _ _ _ _ fr (originals Range)).
 pose (ga:=ArithmeticFusedPrepaidBudgetRule.number G s v (width0 X)(box X) _ _ fr (numbers true)).
 pose (gb:=ArithmeticFusedPrepaidBudgetRule.number G s v (width0 X)(box X) _ _ fr (numbers false)).
 pose (ts:=and_right _ _ _ (and_right _ _ _ sel)). pose (gc:=and_left _ _ _ sel).
 pose (rank:=and_left _ _ _ (and_right _ _ _ sel)).
 pose (npi:=ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo st (originals Function)).
 pose (mx:=Act.source_maximum G (classifier s) (arity v) (domain v) (p 4)(p 5)(p 9)(p 10)(p 11)(p 12)c0 cv
  (ltac:(field st)) ta tb ga gb (ArithmeticFusedFutureTypingDepth.original_fact G s v _ _ st npi) gc ts).
 assert (bx:derives G (Le (u 0) (bound0 X))) by exact (and_left _ _ _ (values l 0 ltac:(lia))).
 assert (price0:price s=ArithmeticFusedFuturePhysicalAssembly.credit_limit (bound s)) by exact (ArithmeticFusedFutureFamilyContext.price_eq fr).
 assert (bp:derives G (Le (pi (u 0) B) (price s))).
 { eapply ArithmeticFusedBinderAssembly.node_bound;[exact bx|exact (small b)|].
   rewrite price0;unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. }
 assert (bs:derives G (Le (sort c0) (price s))).
 { eapply transitive;[exact (ArithmeticFusedPhysicalPrices.source_bound G s v (width0 X)(box X) fr _ _ 3 ts)|].
   eapply transitive with (t:=bound0 X);[apply ArithmeticAdditionCancellation.extend_right|].
   rewrite price0;unfold ArithmeticFusedFuturePhysicalAssembly.credit_limit;ArithmeticFusedZeroSelection.pick. }
 eapply and_right; eapply (Act.computed_product G O s v (width0 X)(box X) fr seed high
    (p 2)(p 4)(p 5)(u 1)(pi (u 0) B)(u 0) B (p 9)(p 11) d (p 10)(p 12)c0 cv one H (V 0) VB).
 - exact (and_left _ _ _ function_point).
 - exact (Back.lifted _ _ _ _ _ _ _ _ b).
 - exact (and_left _ _ _ (and_left _ _ _ (out0 Domain))).
 - exact (and_left _ _ _ (and_left _ _ _ (out0 Range))).
 - exact read.
 - exact ga.
 - exact gb.
 - exact gc.
 - exact mx.
 - exact rank.
 - exact (Act.product_query G s v (width0 X)(box X) fr _ _ _ _ _ ts bp bs).
Defined.
End Named.
Section Named.
Context (G:list formula) (X:request) (u V q:nat->term) (H B VB:term) (b:named G X u V q H B VB).
Let s:=physical X. Let v:=current X. Let p:=assignment X. Let O:=observer X. Let g:=grade X.
Let l:=locals (chosen b). Let r:=prepared l. Let fr:=frame0 r. Let c:=scene r.
Let st:=ArithmeticFusedFutureFamilyContext.facts fr ArithmeticFusedFutureFamilyContext.Started.
Let mo:=ArithmeticFusedFutureFamilyContext.facts fr ArithmeticFusedFutureFamilyContext.OriginModel.
Let seed:=ArithmeticFusedFramedFunding.seed s. Let high:=abs0 O (Succ g).
Let out0:=Back.outputs _ _ _ _ _ _ _ _ b.
Definition classified_product (lambda0:derives G (lambda (u 1))):derives G (target X u B).
Proof.
 pose (cls:=Act.source_classified G O s v (width0 X)(box X) fr seed high (p 2) (pi (p 4)(p 5))(u 1)(pi (u 0) B)(p 3)
  (and_left _ _ _ (function_point G X u V q H B VB b)) (Fam.normalized c) lambda0).
 pose (quoted:=Act.quote G s v (width0 X)(box X) fr (u 0) (and_left _ _ _ (values l 0 ltac:(lia)))
  (ltac:(field (and_left _ _ _ (and_left _ _ _ (out0 Domain)))))).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact cls].
 match goal with |-derives (?a::?ctx) _=>
 pose (i:=fun j:nat=>2+j);pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticTypedEnvironmentSyntax.range (classifier s)) G a);
 pose proof (mv _ quoted) as moved;rewrite ArithmeticQuoteOutputSyntax.certificate_rename in moved;
 eapply ex_elim;[exact moved|];
 match goal with |-derives (?entry::?xs) _=>
  assert (m1:ArithmeticFusedZeroFrameWitnesses.move (a::ctx) (entry::xs) Datatypes.S)
   by (intros P h;apply under;exact (renaming _ _ Datatypes.S h));
  pose (j:=fun x=>Datatypes.S (2+x));
  assert (all:ArithmeticFusedZeroFrameWitnesses.move G (entry::xs) j)
   by (intros P h;unfold j;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (mv _ h)));
  pose (b':=carry G _ j X u V q H B VB all b);
  pose proof (m1 _ (here ctx a)) as sc;
  pose proof (and_right _ _ _ (and_right _ _ _ (here xs entry))) as rd
 end end.
 unfold shift_formula,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold target;rewrite classified_rename,ArithmeticBinaryConstructors.binary_rename,interp_ren.
 eapply (selected _ (move j X)(pm j u)(pm j V)(pm j q)(rn j H)(rn j B)(rn j VB)b' (Var 2)(Var 1)(Var 0)).
 - rewrite class_point_rename in sc.
   assert (pp:rename_parameters Datatypes.S (up_parameters 2 (classifier s))=rename_parameters j (classifier s)).
   { unfold up_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;exact (ArithmeticEquality.rename_term_comp t Datatypes.S (fun i=>2+i)). }
   rewrite pp in sc;unfold ArithmeticClauseFormula.up in sc;rewrite !ArithmeticEquality.rename_term_comp,ArithmeticBinaryConstructors.binary_rename,class_ren in sc;exact sc.
 - match goal with |-derives ?ctx _=>change (derives ctx (ArithmeticFusedBinderAssembly.read (interpretation (move_setup j s)) (rn j (depth v)) (rn j (u 0)) (Var 0))) end.
   rewrite <-(interp_ren s j).
   match type of rd with derives _ ?src=>match goal with |-derives _ ?dst=>
   assert (same:src=dst) by (unfold ArithmeticFusedBinderAssembly.read,shift_term;rewrite !ArithmeticEquality.rename_term_comp;reflexivity);
   rewrite <-same;exact rd end end.
Defined.
End Named.
End ArithmeticFusedOuterContractedProduct.
Print Assumptions ArithmeticFusedOuterContractedProduct.classified_product.
