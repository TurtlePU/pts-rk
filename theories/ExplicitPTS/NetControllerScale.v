From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetGain NetFleetWidth PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMMatrixFile PRAMRagged PRAMPieces PRAMProbeLevels PRAMFirst PRAMCandidate PRAMExpand PRAMChecks PRAMWords PRAMRangePort PRAMAtomic PRAMDescriptors PRAMOpenOwners PRAMOpenEmit PRAMOpenResult PRAMRectangle PRAMCache PRAMOrdinary PRAMStepCells PRAMController.
Import ListNotations.
Lemma shift_neutral n e:degree(PRAMMatrix.shift n e)=degree e /\max_degree(PRAMMatrix.shift n e)=max_degree e /\immediate_max(PRAMMatrix.shift n e)=immediate_max e.
Proof. induction n;[auto|exact IHn]. Qed.
Lemma multiplier_shift n e:multiplier(PRAMMatrix.shift n e)=multiplier e.
Proof. unfold multiplier;now rewrite(proj1(proj2(shift_neutral n e))). Qed.
Lemma level_product q h:product(levels q h)=1.
Proof. induction h;[reflexivity|cbn [levels];rewrite product_cat,IHh;reflexivity]. Qed.
Lemma head_product n e h:product(heads n e h)=product(heads 0 0 0).
Proof. unfold heads,layout,coords,header;repeat rewrite product_cat;cbn [product gain atrow formula multiplier max_degree degree degree_op];
 destruct(shift_neutral e index)as [D [P _]];cbn [degree max_degree]in D,P;rewrite ?D,?P,?multiplier_shift;reflexivity. Qed.
Lemma product_cons k tl:product(k::tl)=gain k*product tl. Proof. reflexivity. Qed.
Lemma rectangle_product q cap n:product(compare_rows q cap n)=product(compare_rows 0 0 0).
Proof. unfold compare_rows;repeat rewrite product_cat;repeat rewrite level_product;reflexivity. Qed.
Lemma query_product q n out:product(query q n out)=product(query 0 0 0).
Proof. unfold query;rewrite !product_cons,!product_cat,!level_product;reflexivity. Qed.
Lemma atomic_product q n out:product(atomic q n out)=product(atomic 0 0 0).
Proof. unfold atomic;repeat rewrite product_cat;rewrite(query_product q n 263),(query_product 0 0 263);reflexivity. Qed.
Lemma simple_product q n:product(simple_requests q n)=product(simple_requests 0 0).
Proof. unfold simple_requests;repeat rewrite product_cat;rewrite (atomic_product q n 271),(atomic_product q n 272);reflexivity. Qed.
Lemma apply_product q n:product(apply_jobs q n)=product(apply_jobs 0 0).
Proof. unfold apply_jobs;repeat rewrite product_cat;rewrite(query_product q n 275);reflexivity. Qed.
Lemma endpoint_product q n:product(endpoints q n)=product(endpoints 0 0).
Proof. unfold endpoints;repeat rewrite product_cat;rewrite(query_product q n 278);reflexivity. Qed.
Lemma fringe_product q n:product(fringes q n)=product(fringes 0 0).
Proof. unfold fringes;repeat rewrite product_cat;rewrite(query_product q n 255),(query_product q n 256);reflexivity. Qed.
Lemma steps_product q cap n mode:product(checked_steps q cap n mode)=product(checked_steps 0 0 0 mode).
Proof. unfold checked_steps,prepared;repeat rewrite product_cat;rewrite(fringe_product q n);reflexivity. Qed.
Lemma table_product n h cap a:product(table_program n h cap a)=product(table_program 0 0 0 0).
Proof. unfold table_program;repeat rewrite product_cat;rewrite(head_product n(scan_depth n)h),(rectangle_product _ _ a);reflexivity. Qed.
Definition fixed_product mode:=product(schedule mode 0 0 0 0 0 0).
Theorem controller_product mode n q a cap fresh steps:product(schedule mode n q a cap fresh steps)=fixed_product mode.
Proof. unfold fixed_product,schedule;destruct mode;repeat rewrite product_cat.
 all:rewrite(rectangle_product q fresh a),(apply_product q a),(simple_product q a),(endpoint_product q a),(steps_product n steps a _);
   first [reflexivity|f_equal;first [reflexivity|etransitivity;[apply table_product|symmetry;apply table_product]]]. Qed.
