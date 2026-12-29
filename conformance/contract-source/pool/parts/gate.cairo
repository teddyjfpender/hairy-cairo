/// Lets one caller in.
#[starknet::component]
pub mod GateComponent {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    use starknet::{ContractAddress, get_caller_address};

    #[storage]
    pub struct Storage {
        pub keeper: ContractAddress,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {
        Opened: Opened,
    }

    #[derive(Drop, starknet::Event)]
    pub struct Opened {
        #[key]
        pub keeper: ContractAddress,
    }

    #[generate_trait]
    pub impl InnerImpl<
        TContractState, +HasComponent<TContractState>, +Drop<TContractState>,
    > of InnerTrait<TContractState> {
        fn open(ref self: ComponentState<TContractState>, keeper: ContractAddress) {
            self.keeper.write(keeper);
            self.emit(Opened { keeper });
        }

        fn check(self: @ComponentState<TContractState>) {
            assert(get_caller_address() == self.keeper.read(), 'not the keeper');
        }
    }
}
