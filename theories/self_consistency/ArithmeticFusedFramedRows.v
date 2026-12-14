(** Query an original row in a supplied rank-zero substitution frame.
    The same terminal worker is retained when that frame opens a binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedGradedLookup
 ArithmeticFusedIndexedRows ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions.
Module ArithmeticFusedFramedRows.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module B:=ArithmeticFusedIndexedRows.ArithmeticFusedIndexedRows.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module A:=ArithmeticFusedZeroFrameActions.ArithmeticFusedZeroFrameActions.
Module R:=B.R. Module I:=B.R.I.
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Definition point F0 p k C e d t T n D E h u V:=
 Imp (Le d (B.T.carrier (F.origin F0))) (Imp (Le (Add (B.T.carrier (F.origin F0)) e) (Add d h))
 (Imp (Le h (R.Q.amount (R.core p))) (Imp (B.L.state (R.core p) (R.seed p) (Add (R.initial p) d) n D)
 (Imp (B.X.slots (F.origin F0) (F.terminal F0) (R.world p h) (R.seed p) (B.top (F.origin F0) p) k C n D E)
 (Imp (run (F.terminal F0) Zero n E t u) (Imp (run (F.terminal F0) Zero n E T V)
 (Imp (ty (F.destination F0) n D u V) (B.X.result (R.world p e) (R.seed p) (Add (R.initial p) d) n D u V)))))))).
Definition box F0 p:=Add (R.Q.amount (R.core p)) (B.K.normal_bound (F.destination F0)).
Definition outputs F0 p k C e d t T n D E:=alls 3 (box F0 p)
 (point (F.up_family 3 F0) (R.map (rn (fun i=>3+i)) p) (up 3 k) (up 3 C) (up 3 e) (up 3 d)
 (up 3 t) (up 3 T) (up 3 n) (up 3 D) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition response F0 p (v:nat->term) k C e d t T:=Imp (F.state F0 v k C)
 (Imp (norm (F.terminal F0) k t) (outputs F0 p k C e d t T (v 12) (v 13) (v 14))).
Definition spec F0 p k C e d t T:=alls 15 (F.box F0)
 (response (F.up_family 15 F0) (R.map (rn (fun i=>15+i)) p) Var (up 15 k) (up 15 C) (up 15 e)
 (up 15 d) (up 15 t) (up 15 T)).
Lemma point_ren F0 p k C e d t T n D E h u V f:rename_formula f (point F0 p k C e d t T n D E h u V)=
 point (F.rename_family f F0) (R.map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f T)
 (rn f n) (rn f D) (rn f E) (rn f h) (rn f u) (rn f V).
Proof. unfold point;cbn [rename_formula];rewrite B.L.state_ren,B.X.slots_ren,!ArithmeticTypedEnvironmentSyntax.replaced_rename,
 ArithmeticTypedEnvironmentSyntax.typing_rename,B.X.result_ren;reflexivity. Qed.
Lemma point_sub F0 p k C e d t T n D E h u V f:subst_formula f (point F0 p k C e d t T n D E h u V)=
 point (F.subst_family f F0) (R.map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f d) (sb f t) (sb f T)
 (sb f n) (sb f D) (sb f E) (sb f h) (sb f u) (sb f V).
Proof. unfold point;cbn [subst_formula];rewrite B.L.state_sub,B.X.slots_sub,!ArithmeticTypedEnvironmentSyntax.replaced_subst,
 ArithmeticTypedEnvironmentSyntax.typing_subst,B.X.result_sub;reflexivity. Qed.
Lemma outputs_ren F0 p k C e d t T n D E f:rename_formula f (outputs F0 p k C e d t T n D E)=
 outputs (F.rename_family f F0) (R.map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f T) (rn f n) (rn f D) (rn f E).
Proof. unfold outputs;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,F.up_ren,
 !ArithmeticBoundedClauseSyntax.up_rename,!R.map_comp;f_equal;f_equal;apply R.map_ext;intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma outputs_sub F0 p k C e d t T n D E f:subst_formula f (outputs F0 p k C e d t T n D E)=
 outputs (F.subst_family f F0) (R.map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f d) (sb f t) (sb f T) (sb f n) (sb f D) (sb f E).
Proof. unfold outputs;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,F.up_sub,
 !ArithmeticGroundHornSyntax.lifted_up,!R.map_comp;f_equal;f_equal;apply R.map_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma response_ren F0 p v k C e d t T f:rename_formula f (response F0 p v k C e d t T)=
 response (F.rename_family f F0) (R.map (rn f) p) (fun i=>rn f (v i)) (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f T).
Proof. unfold response;cbn [rename_formula];rewrite A.state_ren,ArithmeticHereditaryNormalSyntax.normal_rename,outputs_ren;reflexivity. Qed.
Lemma response_sub F0 p v k C e d t T f:subst_formula f (response F0 p v k C e d t T)=
 response (F.subst_family f F0) (R.map (sb f) p) (fun i=>sb f (v i)) (sb f k) (sb f C) (sb f e) (sb f d) (sb f t) (sb f T).
Proof. unfold response;cbn [subst_formula];rewrite A.state_subst,ArithmeticHereditaryNormalSyntax.normal_subst,outputs_sub;reflexivity. Qed.
Lemma map_ren n p f:R.map (rn (ArithmeticClauseRenaming.lift_many n f)) (R.map (rn (fun i=>n+i)) p)=
 R.map (rn (fun i=>n+i)) (R.map (rn f) p).
Proof. rewrite !R.map_comp;apply R.map_ext;intro z;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma map_sub n p f:R.map (sb (ArithmeticGroundHornSyntax.lifts n f)) (R.map (rn (fun i=>n+i)) p)=
 R.map (rn (fun i=>n+i)) (R.map (sb f) p).
Proof. rewrite !R.map_comp;apply R.map_ext;intro z;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma spec_ren F0 p k C e d t T f:rename_formula f (spec F0 p k C e d t T)=
 spec (F.rename_family f F0) (R.map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f T).
Proof. unfold spec;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,response_ren,F.up_ren,
 !ArithmeticBoundedClauseSyntax.up_rename,map_ren;reflexivity. Qed.
Lemma spec_sub F0 p k C e d t T f:subst_formula f (spec F0 p k C e d t T)=
 spec (F.subst_family f F0) (R.map (sb f) p) (sb f k) (sb f C) (sb f e) (sb f d) (sb f t) (sb f T).
Proof. unfold spec;rewrite ArithmeticUniversalBlocks.block_subst,response_sub,F.up_sub,
 !ArithmeticGroundHornSyntax.lifted_up,map_sub;reflexivity. Qed.
Lemma spec_bounded F0 p k C e d t T:bounded (spec F0 p k C e d t T).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply F.state_bounded|].
 apply bounded_imp;[apply ArithmeticHereditaryNormalSyntax.normal_bounded|].
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,B.X.result;
 repeat first [apply B.L.state_bounded|apply B.X.slots_bounded|apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|
 apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply R.V.validity_bounded|apply bounded_imp|constructor]. Qed.
End ArithmeticFusedFramedRows.
Print Assumptions ArithmeticFusedFramedRows.spec_bounded.
