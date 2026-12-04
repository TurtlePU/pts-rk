(** The original checker stays fixed while the output moves along the segment. *)
From SourceInduction Require Import Assembler PacketRows.
From ManuscriptFormationOperator Require Reserve Packet Side.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticScopeCarrier ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Module Origin:=ArithmeticTypedSourceContextOrigin.ArithmeticTypedSourceContextOrigin.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition branch (e:nat->term)c j (a:nat->term):=
 Imp(And(request 814 e c(a 0)(a 1)(a 2)(a 3))
 (And(Origin.possible j(a 4)(a 5)(a 6))(fact(e 1)(Succ(e 0))Lookup[a 5;a 7;a 8])))
 (Reserve.typed(a 3)(a 4)(a 5)(a 8)c).
Definition property e c j:=alls 9(ceiling e)(branch(fun i=>up 9(e i))(up 9 c)(up 9 j)Var).
Definition schema:=property(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma applied e c j a s:subst_formula s(branch e c j a)=
 branch(replaced s e)(st s c)(st s j)(replaced s a).
Proof. unfold branch,request,Origin.possible;cbn [subst_formula];rewrite !fact_subst,
 ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!Origin.form_subst,Reserve.applied.
 unfold binary_row;rewrite fact_subst;unfold index;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma property_sub e c j s:subst_formula s(property e c j)=property(replaced s e)(st s c)(st s j).
Proof. unfold property;rewrite ArithmeticUniversalBlocks.block_subst,applied,!ArithmeticGroundHornSyntax.lifted_up.
 unfold branch,ceiling,replaced,request;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_env e c j:result schema e c j=property e c j.
Proof. unfold result,schema;rewrite property_sub;reflexivity. Qed.
Lemma small:bounded schema.
Proof. apply alls_bounded;unfold branch,request,Origin.possible,binary_row;repeat first
 [apply Reserve.bounded_typed|apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|
 apply bounded_imp|apply bounded_and|apply bounded_or|constructor]. Qed.

Definition service G e c j:=derives G(property e c j).
Definition stepped G e c d D:=forall J f,extends G J f->forall p l i z ix X,
 derives J(request 814 (acted f e)(rn f c)p l i z)->
 derives J(fact(rn f(e 1))(Succ(rn f(e 0)))Lookup[rn f D;ix;X])->
 derives J(Reserve.typed z(rn f d)(rn f D)X(rn f c)).
Lemma change_context G z d D d' D' X c (a:derives G(Eq d d'))(b:derives G(Eq D D'))
 (old:derives G(Reserve.typed z d D X c)):derives G(Reserve.typed z d' D' X c).
Proof.
 pose(A:=eq_subst G d d'(Reserve.typed(shift_term z)(Var 0)(shift_term D)(shift_term X)(shift_term c))).
 pose(B:=eq_subst G D D'(Reserve.typed(shift_term z)(shift_term d')(Var 0)(shift_term X)(shift_term c))).
 unfold inst in A,B;rewrite !Reserve.applied,!instantiate_shift_term in A,B;exact(B b(A a old)).
Qed.
Theorem install G e c k d D v (step:stepped G e c d D):service G e c(Origin.form k d D v).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?B::?K) _=>pose(m:=under_block 9 G(ceiling e)B);pose(A:=here K B)end.
 match goal with |-derives ?J _ => set (world:=J) in * end.
 pose(req:=and_left _ _ _ A). pose(P:=and_right _ _ _ A).
 pose(pos:=and_left _ _ _ P);unfold up in pos;rewrite Origin.form_rename in pos.
 pose(eq:=Origin.recover _ k _ _ _ _ _ _ pos).
 eapply change_context;[exact(and_left _ _ _ eq)|exact(and_right _ _ _ eq)|].
 eapply(step _ _ m (Var 0)(Var 1)(Var 2)(Var 3)(Var 7)(Var 8));[exact req|].
 eapply ArithmeticCallArguments.three_equal;[apply symmetry;exact(and_right _ _ _ eq)|apply eq_reflexivity|apply eq_reflexivity|exact(and_right _ _ _ P)].
Qed.
Theorem read G e c k d D v p l i z ix X
 (row:derives G(source e c(Origin.form k d D v)))(sv:service G e c(Origin.form k d D v))
 (bits:derives G(binary_row(e 0)(e 1)c p l))(idx:derives G(Le(index 814(e 6)l)i))
 (top:derives G(Le i(e 2)))(cap:derives G(Le z(e 3)))(dig:derives G(digit(e 5)(e 4)i z))
 (lk:derives G(fact(e 1)(Succ(e 0))Lookup[D;ix;X])):derives G(Reserve.typed z d D X c).
Proof.
 pose(w:=match k with Origin.wf_case=>Zero|_=>v end).
 pose(a:=fun t=>nth t[p;l;i;z;d;D;w;ix;X]Zero).
 assert(W:derives G(Le(e 0)(ceiling e)))by apply ArithmeticAdditionCancellation.extend_right.
 assert(src:derives G(Le(Origin.form k d D v)(e 0))) by exact(Workspace.field _ _ _ _ _ 1 row).
 assert(fit:forall m,m<9->derives G(Le(a m)(ceiling e))).
 { intros [|[|[|[|[|[|[|[|[|m]]]]]]]]] size;try lia;cbn[a nth].
   - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 bits)W).
   - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 bits)W).
   - eapply transitive;[exact top|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact cap|];eapply transitive;apply ArithmeticDigitBounds.extend_left.
   - eapply transitive;[|exact W];destruct k;unfold Origin.form,cj,unary in src;PacketRows.component src.
   - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 lk)W).
   - eapply transitive;[|exact W];destruct k;unfold w;cbn;try apply zero;unfold Origin.form,unary in src;PacketRows.component src.
   - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 lk)W).
   - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 lk)W). }
 pose proof(ArithmeticUniversalBlocks.assigned 9 G _ _ a fit sv)as all0.
 rewrite applied,!ArithmeticLocalAssignments.assign_up in all0.
 unfold branch,replaced,request in all0;rewrite !ArithmeticLocalAssignments.assign_up in all0.
 eapply imp_elim;[exact all0|];apply and_intro;[exact(and_intro _ _ _ bits(and_intro _ _ _ idx(and_intro _ _ _ top dig)))|].
 apply and_intro;[destruct k;unfold Origin.possible;first[apply or_left,eq_reflexivity|apply or_right,or_left,eq_reflexivity|apply or_right,or_right,eq_reflexivity]|exact lk].
Qed.
Print Assumptions install.
Print Assumptions read.
