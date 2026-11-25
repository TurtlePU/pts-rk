(** The lambda rule's two recursive typings live in the very same earlier
    finite table. Both can be used recursively at the predecessor index. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticClauseRenaming
 ArithmeticFactTransport ArithmeticTypingRowDescent ArithmeticGuardedPlateauSource ArithmeticClauseAssignments ArithmeticFiniteSetActions
 ArithmeticFiniteRowPool ArithmeticLeastRowDescent ArithmeticCapturedBetaEndpoint.
Module ArithmeticGuardedPlateauChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation stage:=ArithmeticTypingRowDescent.state. Local Abbreviation pool:=ArithmeticTypingRowDescent.pool_limit.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation code:=ArithmeticGuardedPlateauSource.code.
Local Abbreviation line O L op xs:=(fact L (low O) (slot op) xs).
Local Abbreviation recp:=ArithmeticRelativeHornArguments.recursive_premise. Local Abbreviation inv:=ArithmeticRelativeHornArguments.argument.
Record siblings G O j n D ann t T table L A B a b cert:=Siblings{
 clock:derives G (stage O j table L);
 table_room:derives G (Le table (pool O)); last_room:derives G (Le L (pool O));
 classification:derives G (Eq (pi A B) T);
 annotation:derives G (line O L Typing [n;D;ann;sort a]); read:derives G (line O L ReadN [n;ann;cert;A]);
 domain:derives G (line O L Typing [n;D;A;sort a]);
 classifier:derives G (line O L Typing [Succ n;ext D A;B;sort b]);
 normalized:derives G (line O L Normal [Succ n;B]);
 body:derives G (line O L Typing [Succ n;ext D A;t;B])}.
Arguments clock {G O j n D ann t T table L A B a b cert} _.
Arguments table_room {G O j n D ann t T table L A B a b cert} _. Arguments last_room {G O j n D ann t T table L A B a b cert} _.
Arguments classifier {G O j n D ann t T table L A B a b cert} _. Arguments body {G O j n D ann t T table L A B a b cert} _.
Definition accepts G O j n D ann t T X:=forall J f,mv G J f->forall table L A B a b cert,
 siblings J (rename_parameters f O) (rn f j) (rn f n) (rn f D) (rn f ann) (rn f t) (rn f T) table L A B a b cert->
 derives J (rename_formula f X).
Local Ltac fields:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition pool_ren O f:rn f (pool O)=pool (rename_parameters f O).
Proof. reflexivity. Qed.
Definition selected G O j n D ann t T table L X (ht:derives G (Le table (pool O))) (hl:derives G (Le L (pool O)))
 (s:derives G (stage O j table L)) (r:derives G (ArithmeticGuardedPlateauSource.rule O L n D ann t T))
 (use:accepts G O j n D ann t T X):derives G X.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact r]. split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch,raise.
 pose (op:=typing_lambda). pose (m:=Succ (syntax_bound O)). pose (N:=low O). pose (R:=syntax_table O).
 match goal with |-derives (?h::?c) _=>
 pose (J:=h::c);pose (mx:=here c h);pose (f:=fun i=>11+i);pose (shift:=ArithmeticSourceModelWitnesses.under_block 11 G (normal_bound O) h);
 let head:=constr:([Var 0;Var 1;lam (Var 2)(Var 3);pi (Var 4)(Var 5)]) in let source:=constr:([n;D;lam ann t;T]) in
 pose proof (inv J op R m L N (slot Typing) head source 0 eq_refl mx) as nk;
 pose proof (inv J op R m L N (slot Typing) head source 1 eq_refl mx) as dc;
 pose proof (inv J op R m L N (slot Typing) head source 2 eq_refl mx) as shape;
 pose proof (inv J op R m L N (slot Typing) head source 3 eq_refl mx) as result0 end.
 cbn [nth] in shape;unfold up in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape) as at0;pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape) as body0.
 assert (sn:derives J (Eq (Succ (Var 0)) (Succ (rn f n)))) by (apply successor;exact nk).
 assert (ed:derives J (Eq (ext (Var 1)(Var 4)) (ext (rn f D)(Var 4)))) by (apply ArithmeticBinaryConstructors.binary_equal;[exact dc|apply eq_reflexivity]).
 pose (node:=code n D ann t T).
 pose (d:=recp J op R m L N node).
 eapply (use _ f shift (rn f table) (rn f L) (Var 4) (Var 5) (Var 7) (Var 9) (Var 6));constructor.
 - pose proof (shift _ s) as ss;rewrite ArithmeticTypingRowDescent.state_ren in ss;exact ss.
 - pose proof (shift _ ht) as h;cbn [rename_formula] in h;rewrite pool_ren in h;exact h.
 - pose proof (shift _ hl) as h;cbn [rename_formula] in h;rewrite pool_ren in h;exact h.
 - exact result0.
 - eapply ArithmeticFactTransport.transport;[|exact (d 0 (slot Typing) [Var 0;Var 1;Var 2;sort (Var 7)] ltac:(cbn;lia) eq_refl mx)];fields.
 - eapply ArithmeticFactTransport.transport;[|exact (d 1 (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl mx)];fields.
 - eapply ArithmeticFactTransport.transport;[|exact (d 2 (slot Typing) [Var 0;Var 1;Var 4;sort (Var 7)] ltac:(cbn;lia) eq_refl mx)];fields.
 - eapply ArithmeticFactTransport.transport;[|exact (d 3 (slot Typing) [Succ (Var 0);ext (Var 1)(Var 4);Var 5;sort (Var 9)] ltac:(cbn;lia) eq_refl mx)];fields.
 - eapply ArithmeticFactTransport.transport;[|exact (d 4 (slot Normal) [Succ (Var 0);Var 5] ltac:(cbn;lia) eq_refl mx)];fields.
 - eapply ArithmeticFactTransport.transport;[|exact (d 5 (slot Typing) [Succ (Var 0);ext (Var 1)(Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl mx)];fields.
Defined.
Definition open0 G O j n D a t T X (h:derives G (ArithmeticGuardedPlateauSource.common O j n D a t T))
 (use:accepts G O j n D a t T X):derives G X.
Proof.
 eapply (eliminate 2 (pool O));[|exact h]. unfold raise.
 match goal with |-derives (?P::?C) _=>pose (w:=here C P);pose (f:=fun i=>2+i);pose (move:=ArithmeticSourceModelWitnesses.under_block 2 G (pool O) P) end.
 eapply (selected _ (up_parameters 2 O) (up 2 j) (up 2 n) (up 2 D) (up 2 a) (up 2 t) (up 2 T) (Var 1)(Var 0));
 [| |exact (and_left _ _ _ w)|exact (and_right _ _ _ w)|].
 - change (up_parameters 2 O) with (rename_parameters f O);rewrite <-pool_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - change (up_parameters 2 O) with (rename_parameters f O);rewrite <-pool_ren;apply under,ArithmeticClauseAssignments.variable_bound;lia.
 - intros J g push table L A B a0 b0 cert facts.
   rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply (use J (fun i=>g (f i)) (ArithmeticSourceStageSelection.compose _ _ _ f g move push) table L A B a0 b0 cert).
   change (up_parameters 2 O) with (rename_parameters f O) in facts;unfold up in facts.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in facts;exact facts.
Defined.
End ArithmeticGuardedPlateauChildren.
Print Assumptions ArithmeticGuardedPlateauChildren.open0.
