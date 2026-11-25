(** Recover the two actual child scripts and outputs of ReadN on a binder.
    Products include the ordinary ReadN-to-ReadA wrapper. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticHereditaryNormalSetup
 ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticReadbackFunctionSyntax ArithmeticRigidReadback
 ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallCongruence ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticTypedSourcePackets.
Module ArithmeticCapturedBinderRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation range Q:=(Succ(normal_bound Q)).
Local Abbreviation dim Q:=(Succ(syntax_bound Q)).
Definition node (lam:bool):=if lam then LamNode else PiNode.
Definition binder lam:=(binary (tag(node lam))).
Definition inner lam:=(binary (certificate_tag(node lam))).
Definition script (lam:bool) a b:=if lam then inner true a b else unary CVar (inner false a b).
Definition exposed G Q lam n A B d t X (head:term->term->term):=forall J f dh dk U V,move G J f->
 derives J (Eq (rn f t)(binder lam U V))->derives J (Eq (rn f d)(head dh dk))->
 derives J (read (rename_parameters f Q)(rn f n)(rn f A) dh U)->derives J (read (rename_parameters f Q)(Succ(rn f n))(rn f B) dk V)->derives J (rename_formula f X).
Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op.
Local Abbreviation branch:=ArithmeticRelativeHornCases.branch.
Local Abbreviation matrix:=ArithmeticRelativeHornActions.matrix.
Local Abbreviation arg:=ArithmeticRelativeHornArguments.argument.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition direct_branch G Q lam n A B d t X (use:exposed G Q lam n A B d t X (inner lam)):
 branch (clause(node lam)) G (normal_bound Q)(syntax_table Q)(dim Q)(normal_table Q)(range Q)
 (query (op lam) [n;binder lam A B;d;t]) X.
Proof.
 unfold branch;rewrite local_size;unfold raise.
 match goal with |-derives (?Ctx::?K) _=>pose (q:=node lam);pose (cl:=clause q);pose (xs:=[n;binder lam A B;d;t]);pose (key:=query (op lam) xs);
 pose (m:=ArithmeticSourceModelWitnesses.under_block 7 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
 pose (args:=fun i=>arg (Ctx::K) cl (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot (op lam))(arguments q) xs i ltac:(destruct lam;reflexivity) inst);
 pose proof (args 0) as en;pose proof (args 1) as ei;pose proof (args 2) as ec;pose proof (args 3) as eo;
 pose proof (first_premise _ q _ _ _ _ key inst) as ra;pose proof (second_premise _ q _ _ _ _ key inst) as rb end.
 unfold cl,q,xs in en,ei,ec,eo;cbn [arguments nth] in en,ei,ec,eo;rewrite local_size in en,ei,ec,eo;unfold up,binder in ei;rewrite binary_rename in ei.
 assert (shape:derives _ (Eq (up 7 t)(binder lam (Var 5)(Var 6)))) by (apply symmetry;exact eo).
 assert (ss:derives _ (Eq (up 7 d)(inner lam (Var 3)(Var 4)))) by (apply symmetry;exact ec).
 pose proof (binary_first _ _ _ _ _ _ ei) as ea;pose proof (binary_second _ _ _ _ _ _ ei) as eb.
 eapply (use _ _ (Var 3)(Var 4)(Var 5)(Var 6) m shape ss).
 - replace (first_normal q) with true in ra by (unfold q,node;destruct lam;reflexivity).
   eapply ArithmeticFactTransport.transport;[|exact ra];eqs.
 - replace (next q (Var 0)) with (Succ(Var 0)) in rb by (unfold q,node;destruct lam;reflexivity).
   eapply ArithmeticFactTransport.transport;[|exact rb];split;[apply successor;exact en|];eqs.
Qed.
Definition atomic G Q n A B d t X (M:derives G (conditions Q))(R:derives G (ArithmeticNormalizedFacts.fact (normal_table Q)(range Q) ReadA [n;binder false A B;d;t]))
 (use:exposed G Q false n A B d t X (inner false)):derives G X.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticNormalizedInversion.atomic_invert G TPi _ _ _ _ _ n _ d t (normal_model _ _ M) R)];split;[exact (direct_branch G Q false n A B d t X use)|exact tt].
Qed.
Definition product G Q n A B d t X (M:derives G (conditions Q))(R:derives G (read Q n (binder false A B) d t))
 (use:exposed G Q false n A B d t X (script false)):derives G X.
Proof.
 eapply (ArithmeticRigidReadback.cases G TPi _ _ _ _ _ n _ d t X);[discriminate|reflexivity| |exact (normal_model _ _ M)|exact R].
 unfold branch,raise.
 match goal with |-derives (?Ctx::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 4 G (normal_bound Q) Ctx);pose proof (here K Ctx) as inst;
 pose (xs:=[n;binder false A B;d;t]);pose (arg0:=fun i=>arg (Ctx::K) read_atomic (syntax_table Q)(dim Q)(normal_table Q)(range Q)(slot ReadN)[Var 0;Var 1;unary CVar(Var 2);Var 3] xs i eq_refl inst);
 pose proof (arg0 0) as en;pose proof (arg0 1) as ei;pose proof (arg0 2) as ec;pose proof (arg0 3) as eo;
 pose proof (ArithmeticReadbackLambdaCases.child (Ctx::K) false (syntax_table Q)(dim Q)(normal_table Q)(range Q)(query ReadN xs) inst) as read0 end.
 cbn [nth] in en,ei,ec,eo;unfold xs in en,ei,ec,eo;cbn [nth] in en,ei,ec,eo;unfold up,binder in ei;rewrite binary_rename in ei.
 pose (f:=fun ii=>4+ii);pose (q:=rename_parameters f Q).
 assert (ra:derives _ (ArithmeticNormalizedFacts.fact (normal_table q)(range q) ReadA [rn f n;binder false (rn f A)(rn f B);Var 2;rn f t])) by (eapply ArithmeticFactTransport.transport;[|exact read0];eqs).
 eapply (atomic _ q (rn f n)(rn f A)(rn f B)(Var 2)(rn f t));[pose proof (m _ M) as mq;rewrite conditions_rename in mq;exact mq|exact ra|].
 intros J g dc dd U V mg et ed read1 read2;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i));pose proof (mg _ ec) as eq;cbn [rename_formula] in eq;rewrite ArithmeticArgumentPruning.unary_rename in eq.
 change (derives J (Eq (unary CVar (rn g(Var 2)))(rn g(rn f d)))) in eq.
 rewrite ArithmeticEquality.rename_term_comp in et,eq.
 eapply (use J fg dc dd U V (join _ _ _ _ _ m mg));[exact et| | |].
 - eapply transitivity;[apply symmetry;exact eq|unfold script,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact ed]].
 - unfold q in read1;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in read1;exact read1.
 - unfold q in read2;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in read2;exact read2.
Qed.
Theorem observe G Q lam n A B d t X (M:derives G (conditions Q))(R:derives G (read Q n (binder lam A B) d t))
 (use:exposed G Q lam n A B d t X (script lam)):derives G X.
Proof.
 destruct lam;[|exact (product _ _ _ _ _ _ _ _ M R use)].
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model _ _ M)|exact R];split;[eapply (ArithmeticReadbackLambdaCases.rejects _ false);exact (normal_model _ _ M)|].
 split;[apply (direct_branch G Q true);exact use|split;[eapply (ArithmeticReadbackLambdaCases.rejects _ true);exact (normal_model _ _ M)|exact tt]].
Qed.
End ArithmeticCapturedBinderRead.
Print Assumptions ArithmeticCapturedBinderRead.observe.
