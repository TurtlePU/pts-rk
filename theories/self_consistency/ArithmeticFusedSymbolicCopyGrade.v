(** A raw substitution and its simultaneous stamp copy preserve the root
    grade of every operand whose root is not the selected variable. The
    non-variable cases inspect only the two actual bounded graph rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedGradeFunctionality ArithmeticRankStampShiftFrame ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticStampCopyViews ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticOperationLeaves ArithmeticSubstitutionNodeView
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticOccurrenceApplicationImages ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticDomainSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicCopyGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation numeral_at:=ArithmeticOccurrenceVariableAction.num. Local Abbreviation var:=(unary TVar).
Definition shape q:=match q with PiNode=>Binder false|LamNode=>Binder true|AppNode=>Application false end.
Definition cell q g:=match q with PiNode=>Zero|_=>g end.
Definition label q g j l r:=match q with AppNode=>app_stamp g l r|_=>binder_stamp (cell q g) j l r end.
Definition locals q f x l r g j (i:nat):=match i with 2=>f|3=>x|4=>l|5=>r|10=>match q with AppNode=>g|_=>j end|11=>g|_=>Zero end.
Lemma label_ren q g j l r f:rn f (label q g j l r)=label q (rn f g)(rn f j)(rn f l)(rn f r).
Proof. destruct q;unfold label,cell,binder_stamp,app_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma cell_ren q g f:rn f (cell q g)=cell q (rn f g).
Proof. destruct q;reflexivity. Qed.
Definition node_out G p e n t a v h q x y l r g j
 (model:derives G (model_at p))(rank:derives G (entry p e n t a v h))
 (raw:derives G (Eq t (binary (tag q) x y)))(deco:derives G (Eq a (label q g j l r))):derives G (Eq (cell q g) v).
Proof.
 pose (s:=locals q x y l r g j).
 assert (R:derives G (Eq (grade (shape q) s) v)).
 { eapply (ArithmeticRankedGradeFunctionality.against G p e n t a v h (shape q) s);[exact model|exact rank|destruct q;apply symmetry;exact raw|destruct q;apply symmetry;exact deco]. }
 destruct q;exact R.
Qed.
Definition at_label G p e n t a v h q f x l r g j box k replacement mark
 (model:derives G (model_at p))(rank:derives G (entry p e n t a v h))
 (mx:derives G (models box))(copied:derives G (cp box k replacement mark (binary (tag q) f x)(label q g j l r) t a))
 (outl outr:term)(deco:derives G (Eq a (label q g j outl outr))):derives G (Eq (cell q g) v).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticSubstitutionNodeView.node_view G q (box 0)(box 1) k replacement f x t (and_left _ _ _ mx)(and_left _ _ _ copied))].
 unfold ArithmeticQuantifierBlocks.raise;match goal with |-derives (?F::?K) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_block 3 G (box 0) F);pose proof (here K F) as row end.
 pose proof (mv _ model) as mm;unfold model_at in mm;rewrite model_rename in mm.
 pose proof (mv _ rank) as rr;unfold entry in rr;rewrite fact_rename in rr.
 pose proof (mv _ deco) as dd;cbn [rename_formula] in dd;rewrite label_ren in dd;cbn [rename_formula];rewrite cell_ren.
 eapply (node_out _ (ren (fun i=>3+i) p));[exact mm|exact rr|eapply and_left;exact row|exact dd].
Defined.
Definition node_copy G p e n t a v h q f x l r g j box k replacement mark
 (model:derives G (model_at p))(rank:derives G (entry p e n t a v h))
 (mx:derives G (models box))(copied:derives G (cp box k replacement mark (binary (tag q) f x)(label q g j l r) t a)):derives G (Eq (cell q g) v).
Proof.
 assert (go:forall J z outl outr,ext G J z->derives J (Eq (rn z a)(label q (rn z g)(rn z j) outl outr))->derives J (rename_formula z (Eq (cell q g) v))).
 { intros J z outl outr mv de;pose proof (mv _ model) as mm;unfold model_at in mm;rewrite model_rename in mm.
   pose proof (mv _ rank) as rr;unfold entry in rr;rewrite fact_rename in rr.
   pose proof (mv _ mx) as xx;rewrite ArithmeticOccurrenceCopyDescent.models_ren in xx.
   pose proof (mv _ copied) as cc;rewrite ArithmeticOccurrenceCopyDescent.move_ren,binary_rename,label_ren in cc.
   cbn [rename_formula];rewrite cell_ren;eapply (at_label J (ren z p));[exact mm|exact rr|exact xx|exact cc|exact de]. }
 destruct q.
 - eapply (ArithmeticStampCopyViews.binder G (box 2)(box 3)(box 0)(box 1) mark k f x l r Zero j false a);[eapply and_right;exact mx|eapply and_right;exact copied|];intros J z b c m de _ _;exact (go J z b c m de).
 - eapply (ArithmeticStampCopyViews.binder G (box 2)(box 3)(box 0)(box 1) mark k f x l r g j true a);[eapply and_right;exact mx|eapply and_right;exact copied|];intros J z b c m de _ _;exact (go J z b c m de).
 - eapply (ArithmeticStampCopyViews.application G (box 2)(box 3)(box 0)(box 1) mark k f x l r g a);[eapply and_right;exact mx|eapply and_right;exact copied|];intros J z b c m de _ _;exact (go J z b c m de).
Defined.
Definition avoids G box k t:=forall K f c,ext G K f->derives K (Eq (var c)(rn f t))->
 derives K (numeral_at (ren f box) c (rn f k))->derives K Bot.
Definition keep_variable G p e n t a v h c g box k replacement mark
 (model:derives G (model_at p))(rank:derives G (entry p e n t a v h))
 (mx:derives G (models box))(copied:derives G (cp box k replacement mark (var c) g t a))
 (avoid:avoids G box k (var c)):derives G (Eq g v).
Proof.
 eapply (ArithmeticOccurrenceVariableAction.copy G box k replacement mark c g t a);[exact mx|exact copied|].
 intros J f mv;split.
 - intros y raw lab;pose (s:=fun i:nat=>match i with 2=>y|_=>rn f g end).
   pose proof (mv _ model) as mm;unfold model_at in mm;rewrite model_rename in mm.
   pose proof (mv _ rank) as rr;unfold entry in rr;rewrite fact_rename in rr.
   eapply (ArithmeticRankedGradeFunctionality.against J (ren f p) (rn f e)(rn f n)(rn f t)(rn f a)(rn f v)(rn f h)(Leaf true) s);
   [exact mm|exact rr|apply symmetry;exact raw|apply symmetry;exact lab].
 - intros num _ _;apply false_elim;eapply (avoid J f (rn f c));[exact mv|rewrite ArithmeticArgumentPruning.unary_rename;apply eq_reflexivity|exact num].
Defined.
Definition sort_copy G p e n t a v h c box k replacement mark
 (model:derives G (model_at p))(rank:derives G (entry p e n t a v h))
 (mx:derives G (models box))(copied:derives G (cp box k replacement mark (unary TSort c) Zero t a)):derives G (Eq Zero v).
Proof.
 pose (s:=fun _:nat=>c);eapply (ArithmeticRankedGradeFunctionality.against G p e n t a v h (Leaf false) s);[exact model|exact rank| |].
 - apply symmetry;eapply ArithmeticOperationLeaves.substitution_sort_value;[eapply and_left;exact mx|eapply and_left;exact copied].
 - eapply (ArithmeticStampCopyViews.sort G (box 2)(box 3)(box 0)(box 1) mark k c Zero a);[eapply and_right;exact mx|eapply and_right;exact copied].
Defined.
Theorem keep G s p e n t a v h d m old oldmark g flag box k replacement mark
 (sm:derives G (model_at s))(start:derives G (entry s d m old oldmark g flag))
 (dm:derives G (model_at p))(dest:derives G (entry p e n t a v h))
 (mx:derives G (models box))(copied:derives G (cp box k replacement mark old oldmark t a))
 (avoid:avoids G box k old):derives G (Eq g v).
Proof.
 eapply (invert G s d m old oldmark g flag);[exact sm|exact start|].
 intros J f mv q locals0 bounds ed en et el eg eh tests data.
 pose proof (mv _ dm) as mm;unfold model_at in mm;rewrite model_rename in mm.
 pose proof (mv _ dest) as rr;unfold entry in rr;rewrite fact_rename in rr.
 pose proof (mv _ mx) as xx;rewrite ArithmeticOccurrenceCopyDescent.models_ren in xx.
 pose proof (mv _ copied) as cc;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cc.
 assert (action:derives J (cp (ren f box)(rn f k)(rn f replacement)(rn f mark)(source q locals0)(stamp q locals0)(rn f t)(rn f a))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cc]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cc]];
   repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 cbn [rename_formula];eapply transitivity;[apply symmetry;exact eg|].
 destruct q as [[]|[]|[]].
 - eapply (keep_variable J (ren f p));[exact mm|exact rr|exact xx|exact action|].
   intros K z c move eq num;eapply (avoid K (fun i=>z(f i)) c (ArithmeticSourceStageSelection.compose G J K f z mv move)).
   + pose proof (move _ et) as e0;cbn [rename_formula] in e0;rewrite rename_term_comp in e0;eapply transitivity;[exact eq|exact e0].
   + unfold numeral_at in num|-*;unfold ren in num;rewrite !rename_term_comp in num;exact num.
 - eapply (sort_copy J (ren f p));[exact mm|exact rr|exact xx|exact action].
 - eapply (node_copy J (ren f p) _ _ _ _ _ _ LamNode);[exact mm|exact rr|exact xx|exact action].
 - eapply (node_copy J (ren f p) _ _ _ _ _ _ PiNode _ _ _ _ Zero);[exact mm|exact rr|exact xx|exact action].
 - eapply (node_copy J (ren f p) _ _ _ _ _ _ AppNode _ _ _ _ _ Zero);[exact mm|exact rr|exact xx|exact action].
 - eapply (node_copy J (ren f p) _ _ _ _ _ _ AppNode _ _ _ _ _ Zero);[exact mm|exact rr|exact xx|exact action].
Qed.
End ArithmeticFusedSymbolicCopyGrade.
Print Assumptions ArithmeticFusedSymbolicCopyGrade.keep.
